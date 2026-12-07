# Rubik's Cube solver

Deterministic two-phase solver for the make.fun `rubiks-cube-solver-01` bounty.

## How it works

- Cubie model with Kociemba-style coordinates: corner twist, edge flip and
  UD-slice position for phase 1; corner permutation, UD-edge permutation and
  slice-edge permutation for phase 2.
- Pruning tables are generated at runtime: pairwise phase-1 tables
  (twist/slice, flip/slice, twist/flip), pairwise phase-2 tables
  (corner/slice-permutation, UD-edge/slice-permutation), an exact phase-1
  distance hash for depth <= 7, and an exact phase-2 BFS table for
  depth <= 7.
- A corner pattern database (corner permutation x twist, 88M states stored
  as nibbles, distances capped at 7) is built at runtime by BFS in the
  WebAssembly kernel. During phase-1 enumeration a branch is pruned when
  its length plus the corner distance can no longer beat the incumbent
  solution, which focuses the node budget on branches that also progress
  the corners toward solved.
- Each cube is searched in 6 views (3 axes x inverse). Phase-1 solutions are
  enumerated by depth and each resulting phase-2 state is solved optimally
  within the remaining bound, keeping the shortest total solution found.
- A long phase-1 pass then spends a global node budget on depths 13-15,
  worst cubes first, with per-cube caps scaled by the incumbent length and
  views ordered by their lower bounds, where a short phase 2 can still
  beat the exhaustive depth<=12 optimum.
- The search kernel is a small embedded WebAssembly module (authored in
  AssemblyScript; all tables are built at runtime into its memory). If
  WebAssembly is unavailable, a pure-JS path remains as fallback with a
  smaller node budget.
- Work is budgeted by node count, never by the clock, so repeated runs on
  the same input produce byte-identical output.

## Run

Node 22, no dependencies:

```sh
MAKEFUN_INPUT_DIR=/input MAKEFUN_OUTPUT_DIR=/output node main.ts
```

Reads `/input/<id>/cube.txt` (54-letter facelet string, faces U R F D L B)
and writes `/output/<id>/solution.txt` (space-separated HTM moves).
