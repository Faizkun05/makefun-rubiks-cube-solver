// Deterministic two-phase Rubik's Cube solver v3 (Kociemba-style coordinates
// plus a corner pattern-database pruning table, capped at depth 8),
// written for the make.fun rubiks-cube-solver-01 bounty.
// Strategy: for each of 6 views (3 axes x inverse), enumerate phase-1
// solutions by depth with pairwise pruning tables plus an exact phase-1
// distance table (depth <= 7), and solve phase 2 with pruning tables plus
// an exact phase-2 BFS table (depth <= 7). The enumeration kernel is a
// small embedded WebAssembly module (authored in AssemblyScript, tables
// built at runtime into its memory); a pure-JS path remains as fallback.
// Work is budgeted by node count, never by the clock, so two runs produce
// identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
// Cubie order: corners URF UFL ULB UBR DFR DLF DBL DRB,
// edges UR UF UL UB DR DF DL DB FR FL BL BR.
// BASIC[face].cp[to] is the cubie that moves into position `to` on a
// clockwise quarter turn of that face; co/eo are orientation deltas.
const BASIC = [
  { cp: [3,0,1,2,4,5,6,7], co: [0,0,0,0,0,0,0,0], ep: [3,0,1,2,4,5,6,7,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [4,1,2,0,7,5,6,3], co: [2,0,0,1,1,0,0,2], ep: [8,1,2,3,11,5,6,7,4,9,10,0], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [1,5,2,3,0,4,6,7], co: [1,2,0,0,2,1,0,0], ep: [0,9,2,3,4,8,6,7,1,5,10,11], eo: [0,1,0,0,0,1,0,0,1,1,0,0] },
  { cp: [0,1,2,3,5,6,7,4], co: [0,0,0,0,0,0,0,0], ep: [0,1,2,3,5,6,7,4,8,9,10,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [0,2,6,3,4,1,5,7], co: [0,1,2,0,0,2,1,0], ep: [0,1,10,3,4,5,9,7,8,2,6,11], eo: [0,0,0,0,0,0,0,0,0,0,0,0] },
  { cp: [0,1,3,7,4,5,2,6], co: [0,0,1,2,0,0,2,1], ep: [0,1,2,11,4,5,6,10,8,9,3,7], eo: [0,0,0,1,0,0,0,1,0,0,1,1] },
];
const CORNER_FACELET = [[8,9,20],[6,18,38],[0,36,47],[2,45,11],[29,26,15],[27,44,24],[33,53,42],[35,17,51]];
const EDGE_FACELET = [[5,10],[7,19],[3,37],[1,46],[32,16],[28,25],[30,43],[34,52],[23,12],[21,41],[50,39],[48,14]];
const CORNER_COLOR = ['URF','UFL','ULB','UBR','DFR','DLF','DBL','DRB'];
const EDGE_COLOR = ['UR','UF','UL','UB','DR','DF','DL','DB','FR','FL','BL','BR'];

function fromFacelets(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    const key = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.indexOf(key);
    if (j < 0) return null;
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b), o = 0;
    if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
    if (j < 0) return null;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Full 18-move edge permutations (single application per move, for leaf replay).
const MOVE_EP = [];
for (let m = 0; m < 18; m++) {
  const f = BASIC[(m / 3) | 0];
  let cur = [0,1,2,3,4,5,6,7,8,9,10,11];
  for (let k = 0; k <= m % 3; k++) { const nxt = new Array(12); for (let to = 0; to < 12; to++) nxt[to] = cur[f.ep[to]]; cur = nxt; }
  MOVE_EP.push(Int8Array.from(cur));
}
function simplify(moves) {
  const out = [];
  for (const m of moves) {
    if (out.length && ((out[out.length - 1] / 3) | 0) === ((m / 3) | 0)) {
      const prev = out.pop();
      const power = ((prev % 3) + 1 + (m % 3) + 1) % 4;
      if (power !== 0) out.push(((m / 3) | 0) * 3 + (power - 1));
    } else out.push(m);
  }
  return out;
}

// ---------- coordinates ----------
function twistCoord(co) { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + co[i]; return x; }
function flipCoord(eo) { let x = 0; for (let i = 0; i < 11; i++) x = x * 2 + eo[i]; return x; }
const Cnk = [];
for (let n = 0; n <= 12; n++) {
  Cnk.push(new Array(13).fill(0));
  Cnk[n][0] = Cnk[n][n] = 1;
  for (let k = 1; k < n; k++) Cnk[n][k] = Cnk[n - 1][k - 1] + Cnk[n - 1][k];
}
function sliceCoord(ep) {
  let rank = 0, idx = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { rank += Cnk[i][idx + 1]; idx++; }
  return rank;
}
const SLICE_GOAL = sliceCoord([0,1,2,3,4,5,6,7,8,9,10,11]);
const POP = new Uint8Array(256);
for (let i = 1; i < 256; i++) POP[i] = POP[i >> 1] + (i & 1);
function permRank(p, offset, n, base) {
  let rank = 0, used = 0;
  for (let i = 0; i < n; i++) {
    const v = p[offset + i] - base;
    const smallerUnused = POP[((1 << v) - 1) & ~used];
    rank = rank * (n - i) + smallerUnused;
    used |= 1 << v;
  }
  return rank;
}
function permFromRank(x, n, out) {
  // Lehmer decode into out[0..n)
  let used = 0;
  const fact = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
  for (let i = 0; i < n; i++) {
    const f = fact[n - 1 - i];
    let idx = (x / f) | 0;
    x %= f;
    let v = -1;
    while (idx >= 0) { v++; if (!(used & (1 << v))) idx--; }
    out[i] = v;
    used |= 1 << v;
  }
}

// ---------- move + pruning tables ----------
let twistMove, flipMove, sliceMove, cornerMove, udEdgeMove, slicePermMove;
let twistSlicePrune, flipSlicePrune, cornerSlicePrune, edgeSlicePrune, twistFlipPrune, cornerDist2;
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const P2_ORDER = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// Search allocation (node budgets only; deterministic). Exported for tuning tests.
const CONFIG = {
  pass1Budget: 450000,
  pass1Depths: [9, 10, 8, 11, 7, 12, 6],
  longBudget: 120000000,
  perCubeCap: 22000000,
  slice: 4000000,
  longDepths: [13, 14, 15],
  viewOrder: [1, 3, 5, 0, 2, 4],
  usePDB: 1,
  comboOrder: 'view',
  enumModes: [0],
  modeOrder: 'last',
  longEngine: 'dfs',
  pdbCap: 7,
  capByBest: 1,
  adaptiveViews: 2,
};


// ---- WASM search kernel (AssemblyScript source in work-v2/kernel.ts, embedded) ----
const WASM_B64 = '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';
const OFF = {"TWIST_MOVE": 0, "FLIP_MOVE": 78736, "SLICE_MOVE": 152464, "CORNER_MOVE": 170288, "UD_EDGE_MOVE": 1621808, "SLICE_PERM_MOVE": 3073328, "TSP": 3074192, "FSP": 4156760, "TFP": 5170520, "CORNER_SLICE": 9649496, "EDGE_SLICE": 10617176, "CORNER_DIST2": 11584856, "P1_KEYS": 11625176, "P2_KEYS": 78734040, "P2_PACKED": 87122648, "MOVE_EP": 91316952, "EP_IN": 91317168, "ENUM_STATE": 91317232, "SOL": 91319280, "PATH": 91319344, "EP_ARR": 91319408, "EP_TMP": 91319472, "P2_PATH": 91319536, "CORNER_PDB": 91319600, "FRONTIER_A": 135409520, "FRONTIER_B": 159409520, "TOTAL": 183409520};
let wasmMem = null, kernel = null;
function initWasm() {
  try {
    const bytes = Buffer.from(WASM_B64, 'base64');
    wasmMem = new WebAssembly.Memory({ initial: Math.ceil(OFF.TOTAL / 65536) });
    const mod = new WebAssembly.Module(bytes);
    const inst = new WebAssembly.Instance(mod, { env: { memory: wasmMem, abort: () => { throw new Error('wasm abort'); } } });
    kernel = inst.exports;
  } catch (e) { kernel = null; wasmMem = null; }
}
function view(name, Type, len) {
  if (wasmMem) return new Type(wasmMem.buffer, OFF[name], len);
  return new Type(len);
}

function buildMoveTables() {
  twistMove = view('TWIST_MOVE', Uint16Array, 2187 * 18);
  flipMove = view('FLIP_MOVE', Uint16Array, 2048 * 18);
  sliceMove = view('SLICE_MOVE', Uint16Array, 495 * 18);
  cornerMove = view('CORNER_MOVE', Uint16Array, 40320 * 18);
  udEdgeMove = view('UD_EDGE_MOVE', Uint16Array, 40320 * 18);
  slicePermMove = view('SLICE_PERM_MOVE', Uint16Array, 24 * 18);
  const cur = new Int8Array(12), nxt = new Int8Array(12);
  for (let x = 0; x < 2187; x++) {
    let t = x, sum = 0;
    const co = new Int8Array(8);
    for (let i = 6; i >= 0; i--) { co[i] = t % 3; t = (t / 3) | 0; sum += co[i]; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const f = BASIC[(m / 3) | 0];
      cur.set(co);
      for (let k = 0; k <= m % 3; k++) {
        for (let to = 0; to < 8; to++) nxt[to] = (cur[f.cp[to]] + f.co[to]) % 3;
        cur.set(nxt.subarray(0, 8));
      }
      twistMove[x * 18 + m] = twistCoord(cur);
    }
  }
  for (let x = 0; x < 2048; x++) {
    const eo = new Int8Array(12);
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (x >> (10 - i)) & 1; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const f = BASIC[(m / 3) | 0];
      cur.set(eo);
      for (let k = 0; k <= m % 3; k++) {
        for (let to = 0; to < 12; to++) nxt[to] = (cur[f.ep[to]] + f.eo[to]) & 1;
        cur.set(nxt);
      }
      flipMove[x * 18 + m] = flipCoord(cur);
    }
  }
  const subsets = new Array(495);
  for (let a = 0; a < 12; a++) for (let b = a + 1; b < 12; b++)
    for (let c = b + 1; c < 12; c++) for (let d = c + 1; d < 12; d++) {
      const ep = new Int8Array(12);
      let u = 0, s = 8;
      for (let i = 0; i < 12; i++) ep[i] = (i === a || i === b || i === c || i === d) ? s++ : u++;
      subsets[sliceCoord(ep)] = ep;
    }
  for (let x = 0; x < 495; x++) {
    const ep = subsets[x];
    for (let m = 0; m < 18; m++) {
      const f = BASIC[(m / 3) | 0];
      cur.set(ep);
      for (let k = 0; k <= m % 3; k++) {
        for (let to = 0; to < 12; to++) nxt[to] = cur[f.ep[to]];
        cur.set(nxt);
      }
      sliceMove[x * 18 + m] = sliceCoord(cur);
    }
  }
  const perm = new Int8Array(12);
  for (let x = 0; x < 40320; x++) {
    permFromRank(x, 8, perm);
    const cp0 = Int8Array.from(perm.subarray(0, 8));
    for (let m = 0; m < 18; m++) {
      const f = BASIC[(m / 3) | 0];
      cur.set(cp0);
      for (let k = 0; k <= m % 3; k++) {
        for (let to = 0; to < 8; to++) nxt[to] = cur[f.cp[to]];
        cur.set(nxt.subarray(0, 8));
      }
      cornerMove[x * 18 + m] = permRank(cur, 0, 8, 0);
    }
    const ep0 = new Int8Array(12);
    ep0.set(cp0); ep0[8] = 8; ep0[9] = 9; ep0[10] = 10; ep0[11] = 11;
    for (let m = 0; m < 18; m++) {
      const f = BASIC[(m / 3) | 0];
      cur.set(ep0);
      for (let k = 0; k <= m % 3; k++) {
        for (let to = 0; to < 12; to++) nxt[to] = cur[f.ep[to]];
        cur.set(nxt);
      }
      // Only meaningful for phase-2 moves (UD edges stay in UD positions).
      let ok = true;
      for (let i = 0; i < 8; i++) if (cur[i] >= 8) { ok = false; break; }
      udEdgeMove[x * 18 + m] = ok ? permRank(cur, 0, 8, 0) : 0;
    }
  }
  for (let x = 0; x < 24; x++) {
    permFromRank(x, 4, perm);
    const ep0 = new Int8Array(12);
    for (let i = 0; i < 8; i++) ep0[i] = i;
    for (let i = 0; i < 4; i++) ep0[8 + i] = perm[i] + 8;
    for (let m = 0; m < 18; m++) {
      const f = BASIC[(m / 3) | 0];
      cur.set(ep0);
      for (let k = 0; k <= m % 3; k++) {
        for (let to = 0; to < 12; to++) nxt[to] = cur[f.ep[to]];
        cur.set(nxt);
      }
      let ok = true;
      for (let i = 8; i < 12; i++) if (cur[i] < 8) { ok = false; break; }
      slicePermMove[x * 18 + m] = ok ? permRank(cur, 8, 4, 8) : 0;
    }
  }
}
function bfsPrune(sizeA, sizeB, moveA, moveB, moves, goalA, goalB, target) {
  const table = target ? target.fill(255) : new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  const start = goalA * sizeB + goalB;
  table[start] = 0;
  queue[qt++] = start;
  while (qh < qt) {
    const idx = queue[qh++];
    const d = table[idx] + 1;
    const a = (idx / sizeB) | 0, b = idx % sizeB;
    const ab = a * 18, bb = b * 18;
    for (let i = 0; i < moves.length; i++) {
      const m = moves[i];
      const ni = moveA[ab + m] * sizeB + moveB[bb + m];
      if (table[ni] === 255) { table[ni] = d; queue[qt++] = ni; }
    }
  }
  return table;
}
function buildTwistFlip() {
  const size = 2187 * 2048;
  const table = view('TFP', Uint8Array, size).fill(255);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  table[0] = 0;
  queue[qt++] = 0;
  while (qh < qt) {
    const idx = queue[qh++];
    const d = table[idx] + 1;
    const tw = (idx / 2048) | 0, fl = idx % 2048;
    const tb = tw * 18, fb = fl * 18;
    for (let m = 0; m < 18; m++) {
      const ni = twistMove[tb + m] * 2048 + flipMove[fb + m];
      if (table[ni] === 255) { table[ni] = d; queue[qt++] = ni; }
    }
  }
  return table;
}

// Exact phase-2 distance table, depth <= 8 (hash table).
let p2Keys, p2Packed, p2Mask;
const P2_MAX_DEPTH = 7;
function p2Hash(cp, ep, sp) {
  return (Math.imul(cp, 1000003) ^ Math.imul(ep, 9176) ^ Math.imul(sp, 131)) & p2Mask;
}
function buildPhase2BFS() {
  const size = 1 << 21;
  p2Mask = size - 1;
  p2Keys = view('P2_KEYS', Uint32Array, size).fill(0xFFFFFFFF);
  p2Packed = view('P2_PACKED', Uint16Array, size);
  const insert = (cp, ep, sp, dist, moveToGoal) => {
    const key = cp * 40320 + ep;
    let h = p2Hash(cp, ep, sp);
    while (true) {
      const k = p2Keys[h];
      if (k === 0xFFFFFFFF) {
        p2Keys[h] = key;
        p2Packed[h] = sp | (dist << 5) | ((moveToGoal + 1) << 9);
        return true;
      }
      if (k === key && (p2Packed[h] & 31) === sp) return false;
      h = (h + 1) & p2Mask;
    }
  };
  let cap = 1024;
  let fCp = new Int32Array(cap), fEp = new Int32Array(cap), fSp = new Int32Array(cap), fPrev = new Int8Array(cap);
  let fLen = 1;
  fCp[0] = 0; fEp[0] = 0; fSp[0] = 0; fPrev[0] = -1;
  insert(0, 0, 0, 0, -1);
  for (let depth = 1; depth <= P2_MAX_DEPTH; depth++) {
    const store = depth < P2_MAX_DEPTH;
    const nCap = store ? Math.max(1024, fLen * 8) : 0;
    const nCp = store ? new Int32Array(nCap) : null;
    const nEp = store ? new Int32Array(nCap) : null;
    const nSp = store ? new Int32Array(nCap) : null;
    const nPrev = store ? new Int8Array(nCap) : null;
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const cp = fCp[i], ep = fEp[i], sp = fSp[i], prev = fPrev[i];
      for (let j = 0; j < P2_ORDER.length; j++) {
        const m = P2_ORDER[j];
        const face = (m / 3) | 0;
        if (prev >= 0 && !moveAllowed(face, prev)) continue;
        const ncp = cornerMove[cp * 18 + m];
        const nep = udEdgeMove[ep * 18 + m];
        const nsp = slicePermMove[sp * 18 + m];
        const invMove = face * 3 + (2 - (m % 3));
        if (insert(ncp, nep, nsp, depth, invMove) && store) {
          nCp[nLen] = ncp; nEp[nLen] = nep; nSp[nLen] = nsp; nPrev[nLen] = face; nLen++;
        }
      }
    }
    fCp = nCp; fEp = nEp; fSp = nSp; fPrev = nPrev; fLen = nLen;
  }
}
function phase2Lookup(cp, ep, sp) {
  const key = cp * 40320 + ep;
  let h = p2Hash(cp, ep, sp);
  while (true) {
    const k = p2Keys[h];
    if (k === 0xFFFFFFFF) return -1;
    if (k === key && (p2Packed[h] & 31) === sp) return p2Packed[h];
    h = (h + 1) & p2Mask;
  }
}

// Exact phase-1 distance table, depth <= 7 (hash table).
let p1Keys, p1Mask;
const P1_MAX_DEPTH = 7;
function buildPhase1BFS() {
  if (kernel) { p1Mask = (1 << 24) - 1; p1Keys = view('P1_KEYS', Uint32Array, 1 << 24); kernel.buildP1(); return; }
  const size = 1 << 24;
  p1Mask = size - 1;
  p1Keys = view('P1_KEYS', Uint32Array, size).fill(0xFFFFFFFF);
  const insert = (tw, fl, sl, d) => {
    const key = (tw * 2048 + fl) * 495 + sl;
    let h = (Math.imul(key, 2654435761) >>> 8) & p1Mask;
    while (true) {
      const k = p1Keys[h];
      if (k === 0xFFFFFFFF) { p1Keys[h] = key; return true; }
      if (k === key) return false;
      h = (h + 1) & p1Mask;
    }
  };
  let fTw = new Int32Array([0]), fFl = new Int32Array([0]), fSl = new Int32Array([SLICE_GOAL]);
  let fLen = 1;
  insert(0, 0, SLICE_GOAL, 0);
  for (let depth = 1; depth <= P1_MAX_DEPTH; depth++) {
    const store = depth < P1_MAX_DEPTH;
    const nCap = store ? Math.max(1024, fLen * 16) : 0;
    const nTw = store ? new Int32Array(nCap) : null;
    const nFl = store ? new Int32Array(nCap) : null;
    const nSl = store ? new Int32Array(nCap) : null;
    let nLen = 0;
    for (let i = 0; i < fLen; i++) {
      const tw = fTw[i], fl = fFl[i], sl = fSl[i];
      const tb = tw * 18, fb = fl * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ntw = twistMove[tb + m], nfl = flipMove[fb + m], nsl = sliceMove[sb + m];
        if (insert(ntw, nfl, nsl, depth) && store) {
          nTw[nLen] = ntw; nFl[nLen] = nfl; nSl[nLen] = nsl; nLen++;
        }
      }
    }
    fTw = nTw; fFl = nFl; fSl = nSl; fLen = nLen;
  }
}
function phase1ExactDist(tw, fl, sl) {
  const key = (tw * 2048 + fl) * 495 + sl;
  let h = (Math.imul(key, 2654435761) >>> 8) & p1Mask;
  while (true) {
    const k = p1Keys[h];
    if (k === 0xFFFFFFFF) return -1;
    if (k === key) return 0;
    h = (h + 1) & p1Mask;
  }
}

function initTables() {
  initWasm();
  buildMoveTables();
  const all = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17];
  twistSlicePrune = bfsPrune(2187, 495, twistMove, sliceMove, all, 0, SLICE_GOAL, view('TSP', Uint8Array, 2187 * 495));
  flipSlicePrune = bfsPrune(2048, 495, flipMove, sliceMove, all, 0, SLICE_GOAL, view('FSP', Uint8Array, 2048 * 495));
  cornerSlicePrune = bfsPrune(40320, 24, cornerMove, slicePermMove, PHASE2_MOVES, 0, 0, view('CORNER_SLICE', Uint8Array, 40320 * 24));
  edgeSlicePrune = bfsPrune(40320, 24, udEdgeMove, slicePermMove, PHASE2_MOVES, 0, 0, view('EDGE_SLICE', Uint8Array, 40320 * 24));
  twistFlipPrune = buildTwistFlip();
  cornerDist2 = view('CORNER_DIST2', Uint8Array, 40320).fill(255);
  {
    const q = new Int32Array(40320);
    let qh = 0, qt = 0;
    cornerDist2[0] = 0; q[qt++] = 0;
    while (qh < qt) {
      const cp = q[qh++];
      const d = cornerDist2[cp] + 1;
      for (const m of PHASE2_MOVES) {
        const ncp = cornerMove[cp * 18 + m];
        if (cornerDist2[ncp] === 255) { cornerDist2[ncp] = d; q[qt++] = ncp; }
      }
    }
  }
  buildPhase2BFS();
  buildPhase1BFS();
  if (kernel) kernel.buildCornerPDB(CONFIG.pdbCap);
  if (wasmMem) {
    const mem = new Uint8Array(wasmMem.buffer);
    for (let m = 0; m < 18; m++) mem.set(MOVE_EP[m], OFF.MOVE_EP + m * 12);
  }
}

// ---------- search ----------
const OPP = [3, 4, 5, 0, 1, 2];
function moveAllowed(face, prevFace) {
  if (face === prevFace) return false;
  if (prevFace >= 0 && OPP[face] === prevFace && face < prevFace) return false;
  return true;
}
const MOVES_BY_PREV = [];
for (let prev = -1; prev < 6; prev++) {
  const list = [];
  for (const face of [0, 3, 1, 4, 2, 5]) {
    if (prev >= 0 && !moveAllowed(face, prev)) continue;
    for (const p of [1, 0, 2]) list.push(face * 3 + p);
  }
  MOVES_BY_PREV.push(Int8Array.from(list));
}
const P2_BY_PREV = [];
for (let prev = -1; prev < 6; prev++) {
  const list = [];
  for (const m of P2_ORDER) {
    if (prev >= 0 && !moveAllowed((m / 3) | 0, prev)) continue;
    list.push(m);
  }
  P2_BY_PREV.push(Int8Array.from(list));
}

function phase2Search(cp, ep, sp, maxDepth, budget) {
  if (cp === 0 && ep === 0 && sp === 0) return [];
  const path = new Int8Array(maxDepth + P2_MAX_DEPTH);
  let foundLen = -1;
  const cm = cornerMove, em = udEdgeMove, sm = slicePermMove;
  const csp = cornerSlicePrune, esp = edgeSlicePrune;
  function dfs(cp, ep, sp, depth, prevFace, used) {
    if (++budget.nodes > budget.limit) { budget.exceeded = true; return true; }
    if (depth <= P2_MAX_DEPTH) {
      const packed = phase2Lookup(cp, ep, sp);
      if (packed >= 0) {
        const dist = (packed >> 5) & 15;
        if (dist <= depth) {
          // Reconstruct by following move-to-goal links.
          let c = cp, e = ep, s = sp, n = used;
          while (!(c === 0 && e === 0 && s === 0)) {
            const pk = phase2Lookup(c, e, s);
            const mv = ((pk >> 9) & 31) - 1;
            path[n++] = mv;
            c = cm[c * 18 + mv]; e = em[e * 18 + mv]; s = sm[s * 18 + mv];
          }
          foundLen = n;
          return true;
        }
      }
      return false;
    }
    const a = csp[cp * 24 + sp], b = esp[ep * 24 + sp];
    if ((a > b ? a : b) > depth) return false;
    const list = P2_BY_PREV[prevFace + 1];
    for (let i = 0; i < list.length; i++) {
      const m = list[i];
      path[used] = m;
      if (dfs(cm[cp * 18 + m], em[ep * 18 + m], sm[sp * 18 + m], depth - 1, (m / 3) | 0, used + 1)) return true;
      if (budget.exceeded) return true;
    }
    return false;
  }
  dfs(cp, ep, sp, maxDepth, -1, 0);
  if (foundLen < 0) return null;
  return Array.from(path.subarray(0, foundLen));
}

// Enumerate phase-1 solutions for the given depths; keep improving `best`.
function searchView(cube, initialBest, budget, d1Order) {
  const tw0 = twistCoord(cube.co), fl0 = flipCoord(cube.eo), sl0 = sliceCoord(cube.ep);
  const cp0 = permRank(cube.cp, 0, 8, 0);
  let best = initialBest, bestSol = null;
  let nodes = budget.nodes;
  const limit = budget.limit;
  const path = new Int8Array(24);
  const tsp = twistSlicePrune, fsp = flipSlicePrune, tfp = twistFlipPrune;
  const tm = twistMove, fm = flipMove, sm = sliceMove, cm = cornerMove;
  const hRoot = Math.max(tsp[tw0 * 495 + sl0], fsp[fl0 * 495 + sl0], tfp[tw0 * 2048 + fl0]);
  const epArr = new Int8Array(12), epTmp = new Int8Array(12);
  for (const d1 of d1Order) {
    if (d1 < hRoot || d1 >= best) continue;
    const dfs = (tw, fl, sl, cp, depth, prevFace, used) => {
      if (++nodes > limit) { budget.exceeded = true; return true; }
      if (depth === 0) {
        const d2max = best - d1 - 1;
        if (d2max < 0 || cornerDist2[cp] > d2max) return false;
        for (let i = 0; i < 12; i++) epArr[i] = cube.ep[i];
        for (let i = 0; i < used; i++) {
          const perm = MOVE_EP[path[i]];
          for (let to = 0; to < 12; to++) epTmp[to] = epArr[perm[to]];
          epArr.set(epTmp);
        }
        const sp = permRank(epArr, 8, 4, 8);
        if (cornerSlicePrune[cp * 24 + sp] > d2max) return false;
        const ep = permRank(epArr, 0, 8, 0);
        if (edgeSlicePrune[ep * 24 + sp] > d2max) return false;
        budget.nodes = nodes;
        const sol2 = phase2Search(cp, ep, sp, d2max, budget);
        nodes = budget.nodes;
        if (sol2) {
          const total = simplify([...Array.from(path.subarray(0, used)), ...sol2]);
          if (total.length < best) { best = total.length; bestSol = total; }
        }
        return false;
      }
      if (depth === P1_MAX_DEPTH) { const ed = phase1ExactDist(tw, fl, sl); if (ed < 0 || ed > depth) return false; }
      const list = MOVES_BY_PREV[prevFace + 1];
      const tb = tw * 18, fb = fl * 18, sb = sl * 18, cb = cp * 18;
      const rem = depth - 1;
      for (let i = 0; i < list.length; i++) {
        const m = list[i];
        const ntw = tm[tb + m], nfl = fm[fb + m], nsl = sm[sb + m];
        if (tfp[ntw * 2048 + nfl] > rem) continue;
        if (tsp[ntw * 495 + nsl] > rem) continue;
        if (fsp[nfl * 495 + nsl] > rem) continue;
        if (rem > 0 && ntw === 0 && nfl === 0 && nsl === SLICE_GOAL) continue;
        path[used] = m;
        if (dfs(ntw, nfl, nsl, cm[cb + m], rem, (m / 3) | 0, used + 1)) return true;
        if (budget.exceeded) return true;
      }
      return false;
    };
    dfs(tw0, fl0, sl0, cp0, d1, -1, 0);
    if (budget.exceeded) break;
  }
  budget.nodes = nodes;
  return bestSol ? { moves: bestSol, length: best } : null;
}


// Kernel-backed phase-1 enumeration for one view over the given depths.
function searchViewKernel(cube, initialBest, budget, d1Order, mode = 0) {
  const tw0 = twistCoord(cube.co), fl0 = flipCoord(cube.eo), sl0 = sliceCoord(cube.ep);
  const cp0 = permRank(cube.cp, 0, 8, 0);
  const hRoot = Math.max(twistSlicePrune[tw0 * 495 + sl0], flipSlicePrune[fl0 * 495 + sl0], twistFlipPrune[tw0 * 2048 + fl0]);
  const mem = new Uint8Array(wasmMem.buffer);
  mem.set(cube.ep, OFF.EP_IN);
  let best = initialBest, bestSol = null;
  for (const d1 of d1Order) {
    if (d1 < hRoot || d1 >= best) continue;
    const remaining = budget.limit - budget.nodes;
    if (remaining <= 0) { budget.exceeded = true; break; }
    const found = kernel.search(tw0, fl0, sl0, cp0, best, remaining, d1, mode);
    budget.nodes += kernel.nodesUsed();
    if (kernel.exceeded()) budget.exceeded = true;
    if (found > 0 && found < best) {
      best = found;
      bestSol = Array.from(mem.subarray(OFF.SOL, OFF.SOL + found));
    }
    if (budget.exceeded) break;
  }
  return bestSol ? { moves: bestSol, length: best } : null;
}
function searchAny(cube, best, budget, d1Order) {
  return kernel ? searchViewKernel(cube, best, budget, d1Order) : searchView(cube, best, budget, d1Order);
}

// ---------- views (3 axes x inverse) ----------
const FACELET_POS = [], FACELET_NORM = [];
for (let face = 0; face < 6; face++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  let p, n;
  if (face === 0) { p = [c - 1, 1, r - 1]; n = [0, 1, 0]; }
  else if (face === 1) { p = [1, 1 - r, 1 - c]; n = [1, 0, 0]; }
  else if (face === 2) { p = [c - 1, 1 - r, 1]; n = [0, 0, 1]; }
  else if (face === 3) { p = [c - 1, -1, 1 - r]; n = [0, -1, 0]; }
  else if (face === 4) { p = [-1, 1 - r, c - 1]; n = [-1, 0, 0]; }
  else { p = [1 - c, 1 - r, -1]; n = [0, 0, -1]; }
  FACELET_POS.push(p); FACELET_NORM.push(n);
}
const FACELET_INDEX = new Map();
FACELET_POS.forEach((p, i) => FACELET_INDEX.set(p.join(',') + '|' + FACELET_NORM[i].join(','), i));
const DIR_FACE = new Map([['0,1,0','U'],['0,-1,0','D'],['1,0,0','R'],['-1,0,0','L'],['0,0,1','F'],['0,0,-1','B']]);
const FACE_DIR = { U: [0,1,0], D: [0,-1,0], R: [1,0,0], L: [-1,0,0], F: [0,0,1], B: [0,0,-1] };
const ROTATIONS = [
  ([x, y, z]) => [x, y, z],
  ([x, y, z]) => [x, -z, y],
  ([x, y, z]) => [-y, x, z],
];
function rotateFacelets(s, rotIdx) {
  const rot = ROTATIONS[rotIdx];
  const rename = {};
  for (const f of FACES) rename[f] = DIR_FACE.get(rot(FACE_DIR[f]).join(','));
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = rot(FACELET_POS[i]), n = rot(FACELET_NORM[i]);
    out[FACELET_INDEX.get(p.join(',') + '|' + n.join(','))] = rename[s[i]];
  }
  return { str: out.join(''), rename };
}
function invertCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function invertMoves(moves) {
  return moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + (2 - (m % 3)));
}
function makeViews(faceletStr) {
  const views = [];
  for (let rot = 0; rot < 3; rot++) {
    const { str, rename } = rotateFacelets(faceletStr, rot);
    const cube = fromFacelets(str);
    const invRename = {};
    for (const f of FACES) invRename[rename[f]] = f;
    const mapBack = (moves) => moves.map((m) => FACES.indexOf(invRename[FACES[(m / 3) | 0]]) * 3 + (m % 3));
    views.push({ cube, map: mapBack });
    views.push({ cube: invertCube(cube), map: (moves) => mapBack(invertMoves(moves)) });
  }
  return views;
}

// Resumable phase-1 enumerator for long phase-1 depths (13-14), where a
// short phase 2 can still beat the exhaustive d1<=12 optimum. Explicit stack
// so many (view, depth) enumerators can be interleaved in node slices.
function makeEnumerator(cube, d1, state, mapBack) {
  const path = new Int8Array(24);
  const sTw = new Int32Array(32), sFl = new Int32Array(32), sSl = new Int32Array(32), sCp = new Int32Array(32);
  const sDepth = new Int8Array(32), sPrev = new Int8Array(32), sNext = new Int8Array(32), sEntered = new Uint8Array(32);
  sTw[0] = twistCoord(cube.co); sFl[0] = flipCoord(cube.eo); sSl[0] = sliceCoord(cube.ep);
  sCp[0] = permRank(cube.cp, 0, 8, 0);
  sDepth[0] = d1; sPrev[0] = -1;
  let sp = 1;
  const cpArr = new Int8Array(8), epArr = new Int8Array(12);
  const cpTmp = new Int8Array(8), epTmp = new Int8Array(12);
  let done = false;
  return {
    get done() { return done; },
    step(sliceNodes) {
      let nodes = 0;
      while (sp > 0 && nodes < sliceNodes) {
        const fr = sp - 1;
        const depth = sDepth[fr];
        const used = d1 - depth;
        if (!sEntered[fr]) {
          sEntered[fr] = 1;
          nodes++;
          if (depth === 0) {
            const d2max = state.best - d1 - 1;
            const cp = sCp[fr];
            if (d2max >= 0 && cornerDist2[cp] <= d2max) {
              for (let i = 0; i < 12; i++) epArr[i] = cube.ep[i];
              for (let i = 0; i < used; i++) {
                const perm = MOVE_EP[path[i]];
                for (let to = 0; to < 12; to++) epTmp[to] = epArr[perm[to]];
                epArr.set(epTmp);
              }
              const spc = permRank(epArr, 8, 4, 8);
              if (cornerSlicePrune[cp * 24 + spc] <= d2max) {
                const ep = permRank(epArr, 0, 8, 0);
                if (edgeSlicePrune[ep * 24 + spc] <= d2max) {
                  const budget = { nodes: 0, limit: Math.max(0, sliceNodes - nodes), exceeded: false };
                  const sol2 = phase2Search(cp, ep, spc, d2max, budget);
                  nodes += budget.nodes;
                  if (sol2) {
                    const total = simplify(mapBack([...Array.from(path.subarray(0, used)), ...sol2]));
                    if (total.length < state.best) {
                      state.best = total.length;
                      state.bestSol = total;
                    }
                  }
                }
              }
            }
            sp--;
            continue;
          }
          if (depth === P1_MAX_DEPTH) { const ed = phase1ExactDist(sTw[fr], sFl[fr], sSl[fr]); if (ed < 0 || ed > depth) { sp--; continue; } }
          if (depth > 0 && sTw[fr] === 0 && sFl[fr] === 0 && sSl[fr] === SLICE_GOAL) { sp--; continue; }
        }
        const list = MOVES_BY_PREV[sPrev[fr] + 1];
        if (sNext[fr] < list.length) {
          const m = list[sNext[fr]++];
          const ntw = twistMove[sTw[fr] * 18 + m];
          const nfl = flipMove[sFl[fr] * 18 + m];
          const nsl = sliceMove[sSl[fr] * 18 + m];
          if (twistFlipPrune[ntw * 2048 + nfl] > depth - 1) continue;
          if (twistSlicePrune[ntw * 495 + nsl] > depth - 1) continue;
          if (flipSlicePrune[nfl * 495 + nsl] > depth - 1) continue;
          path[used] = m;
          sTw[sp] = ntw; sFl[sp] = nfl; sSl[sp] = nsl;
          sCp[sp] = cornerMove[sCp[fr] * 18 + m];
          sDepth[sp] = depth - 1; sPrev[sp] = (m / 3) | 0; sNext[sp] = 0; sEntered[sp] = 0;
          sp++;
        } else {
          sp--;
        }
      }
      if (sp === 0) done = true;
      return nodes;
    },
  };
}

// Long phase-1 pass over a whole set: worst cubes first, inverse views
// first, depths 13 then 14 per view, with a global node budget.
function longPassSet(faceletStrs, states, totalNodeBudget) {
  const order = [];
  for (const vi of [1, 3, 5, 0, 2, 4]) for (const d1 of [13, 14]) order.push([d1, vi]);
  const eligible = states
    .map((state, i) => ({ state, i, views: makeViews(faceletStrs[i]) }))
    .filter((x) => x.state.best > 17)
    .sort((a, b) => b.state.best - a.state.best || a.i - b.i);
  let used = 0;
  for (const { state, views } of eligible) {
    let cubeUsed = 0;
    for (const [d1, vi] of order) {
      if (used >= totalNodeBudget || cubeUsed >= 4000000) break;
      const before = state.best;
      const en = makeEnumerator(views[vi].cube, d1, state, views[vi].map);
      let comboUsed = 0;
      while (comboUsed < 2000000 && used < totalNodeBudget && cubeUsed < 4000000 && !en.done && state.best === before) {
        const step = Math.min(200000, 2000000 - comboUsed, totalNodeBudget - used, 4000000 - cubeUsed);
        const n = en.step(step);
        comboUsed += n; used += n; cubeUsed += n;
      }
    }
  }
  return used;
}


// Kernel long phase-1 pass: resumable enumerators (d1=13,14 per view),
// worst cubes first, each cube capped at 12M nodes in 4M slices per
// (view, depth) combo, 70M nodes total. Deterministic node budgeting.
function longPassKernel(faceletStrs, states, totalNodeBudget) {
  const combos = [];
  const viewOrderEff = CONFIG.adaptiveViews >= 3 ? [0, 1, 2, 3, 4, 5] : CONFIG.viewOrder;
  if (CONFIG.modeOrder === 'first') {
    for (const mode of CONFIG.enumModes) for (const vi of viewOrderEff) for (const d1 of CONFIG.longDepths) combos.push([d1, vi, mode]);
  } else if (CONFIG.comboOrder === 'view') {
    for (const vi of viewOrderEff) for (const d1 of CONFIG.longDepths) for (const mode of CONFIG.enumModes) combos.push([d1, vi, mode]);
  } else {
    for (const d1 of CONFIG.longDepths) for (const vi of viewOrderEff) for (const mode of CONFIG.enumModes) combos.push([d1, vi, mode]);
  }
  const mem = new Uint8Array(wasmMem.buffer);
  const eligible = states
    .map((state, i) => {
      const views = makeViews(faceletStrs[i]);
      if (CONFIG.adaptiveViews && kernel) {
        const scored = views.map((v, vi) => {
          const tw = twistCoord(v.cube.co), fl = flipCoord(v.cube.eo), sl = sliceCoord(v.cube.ep);
          const h1 = Math.max(twistSlicePrune[tw * 495 + sl], flipSlicePrune[fl * 495 + sl], twistFlipPrune[tw * 2048 + fl]);
          const hp = kernel.cornerPDBAt(permRank(v.cube.cp, 0, 8, 0), tw);
          return { v, vi, h: Math.max(h1, hp), h1 };
        });
        scored.sort((a, b) => (CONFIG.adaptiveViews === 1 || CONFIG.adaptiveViews === 4) ? (a.h - b.h || a.vi - b.vi) : (b.h - a.h || a.vi - b.vi));
        // keep inverse-view preference as tie-break via original order in CONFIG.viewOrder positions
        return { state, i, views: scored.map((x) => x.v), enums: new Array(combos.length).fill(null) };
      }
      return { state, i, views, enums: new Array(combos.length).fill(null) };
    })
    .filter((x) => x.state.best > 16)
    .sort((a, b) => b.state.best - a.state.best || a.i - b.i);
  let used = 0;
  const stepCombo = (item, ci) => {
    if (used >= totalNodeBudget || item.state.best <= 16) return 0;
    const [d1, vi, mode] = combos[ci];
    let en = item.enums[ci];
    if (en && en.done) return 0;
    if (!en) {
      const cube = item.views[vi].cube;
      mem.set(cube.ep, OFF.EP_IN);
      kernel.initEnum(twistCoord(cube.co), flipCoord(cube.eo), sliceCoord(cube.ep), permRank(cube.cp, 0, 8, 0), d1, item.state.best, mode || 0);
      en = { blob: mem.slice(OFF.ENUM_STATE, OFF.ENUM_STATE + 2048), done: false };
      item.enums[ci] = en;
    }
    if (CONFIG.longEngine === 'dfs') {
      if (en.done) return 0;
      const cube = item.views[vi].cube;
      mem.set(cube.ep, OFF.EP_IN);
      const foundD = kernel.search(twistCoord(cube.co), flipCoord(cube.eo), sliceCoord(cube.ep), permRank(cube.cp, 0, 8, 0), item.state.best, Math.min(CONFIG.slice, totalNodeBudget - used), d1, mode || 0);
      const nodesD = kernel.nodesUsed();
      used += nodesD;
      en.done = true;
      if (foundD > 0) {
        const moves = Array.from(mem.subarray(OFF.SOL, OFF.SOL + foundD));
        const total = simplify(item.views[vi].map(moves));
        if (total.length < item.state.best) { item.state.best = total.length; item.state.bestSol = total; }
      }
      return nodesD;
    }
    mem.set(en.blob, OFF.ENUM_STATE);
    kernel.setEnumBest(item.state.best);
    const found = kernel.stepEnum(Math.min(CONFIG.slice, totalNodeBudget - used));
    const nodes = kernel.nodesUsed();
    used += nodes;
    en.done = kernel.enumDone() === 1;
    en.blob = mem.slice(OFF.ENUM_STATE, OFF.ENUM_STATE + 2048);
    if (found > 0) {
      const moves = Array.from(mem.subarray(OFF.SOL, OFF.SOL + found));
      const total = simplify(item.views[vi].map(moves));
      if (total.length < item.state.best) { item.state.best = total.length; item.state.bestSol = total; }
    }
    return nodes;
  };
  // Round-robin slices across (depth, view) combos, worst cubes first;
  // repeat rounds until per-cube cap or global budget is spent or every
  // combo is exhausted / cube already at 16.
  const cubeUsed = new Map(eligible.map((item) => [item, 0]));
  const capFor = (item) => {
    if (!CONFIG.capByBest) return CONFIG.perCubeCap;
    const b = item.state.best;
    const f = b >= 20 ? 1.6 : b === 19 ? 1.15 : b === 18 ? 0.75 : 0.45;
    return Math.floor(CONFIG.perCubeCap * f);
  };
  let progress = true;
  while (progress && used < totalNodeBudget) {
    progress = false;
    for (const item of eligible) {
      if (used >= totalNodeBudget) break;
      if (item.state.best <= 16 || cubeUsed.get(item) >= capFor(item)) continue;
      for (let ci = 0; ci < combos.length; ci++) {
        if (used >= totalNodeBudget || cubeUsed.get(item) >= capFor(item) || item.state.best <= 16) break;
        const n = stepCombo(item, ci);
        if (n > 0) { cubeUsed.set(item, cubeUsed.get(item) + n); progress = true; }
      }
    }
  }
  return used;
}

function solveSet(faceletStrs) {
  if (kernel) kernel.setUsePDB(CONFIG.usePDB);
  const states = faceletStrs.map((s) => {
    const sol = solveCube(s);
    return { best: sol.length, bestSol: sol };
  });
  if (kernel) longPassKernel(faceletStrs, states, CONFIG.longBudget);
  else longPassSet(faceletStrs, states, 26000000);
  return states.map((st) => st.bestSol);
}

function solveCube(faceletStr) {
  const views = makeViews(faceletStr);
  let best = 21, bestSol = null;
  for (const view of views) {
    const budget = { nodes: 0, limit: CONFIG.pass1Budget, exceeded: false };
    const res = searchAny(view.cube, best, budget, CONFIG.pass1Depths);
    if (res) {
      const mapped = simplify(view.map(res.moves));
      if (mapped.length < best) { best = mapped.length; bestSol = mapped; }
    }
  }
  if (!bestSol) {
    // Fallback: accept up to 22 moves with a larger node budget.
    best = 23;
    for (const view of views) {
      const budget = { nodes: 0, limit: 3000000, exceeded: false };
      const res = searchAny(view.cube, best, budget, [9, 10, 8, 11, 7, 12, 6]);
      if (res) {
        const mapped = simplify(view.map(res.moves));
        if (mapped.length < best) { best = mapped.length; bestSol = mapped; }
      }
      if (bestSol) break;
    }
  }
  return bestSol || [];
}

export function cornerPDBAt(cp, tw) { return kernel ? kernel.cornerPDBAt(cp, tw) : -1; }
export { initTables, solveCube, solveSet, searchView, makeViews, fromFacelets, simplify, moveName, makeEnumerator, CONFIG };
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
if (process.argv[1] && process.argv[1].endsWith('main.ts')) {
initTables();
const ids = readdirSync(I).sort();
const allFacelets = ids.map((id) => readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
const allMoves = solveSet(allFacelets);
ids.forEach((id, i) => {
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), allMoves[i].map(moveName).join(' ') + '\n');
});
}
