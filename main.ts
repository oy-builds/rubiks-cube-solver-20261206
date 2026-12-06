// Rubik's Cube solver — an original two-phase solver, written for
// rubiks-cube-solver-01-run-20261206.
//
// Design (Herbert Kociemba's two-phase algorithm, reimplemented from the
// published description of the method, not from any solver's source):
//   Phase 1 drives a scrambled cube into the subgroup H = <U, D, R2, F2, L2,
//   B2> (every edge and corner oriented, the four slice edges inside the
//   middle slice) with an iterative-deepening search pruned by two
//   pattern tables (slice x twist, slice x flip).
//   Phase 2 finishes inside H with a second iterative-deepening search
//   pruned by two more tables (slice-permutation x corner-permutation x
//   parity, slice-permutation x edge-permutation x parity).
// The two phases are searched as Kociemba's algorithm does: phase 1 by
// increasing depth d1, enumerating every prefix of that length that lands
// in H, and for each such prefix phase 2 by iterative deepening on the
// moves left. The search is driven by a deterministic node budget (never
// the wall clock), so two runs write identical bytes. Solutions are
// improved by re-running the search with a lower length bound until a
// floor is reached or the node budget for the set is spent.
//
// Run: node main.ts  (reads /input/<id>/cube.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the paths, as the kit's starter does). Node 22, no deps.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// ------------------------------------------------------------------ budgets
// Node budget for the whole set of 10 cubes. Measured on this machine at
// ~15M nodes/s: 30M nodes per cube is ~2 s of search, ~24 s for the set
// including the ~3 s of table building — well inside the 60 s wall.
// A second improvement round buys nothing (measured: identical lengths),
// so each cube gets exactly one improvement round after its fallback.
const TOTAL_NODES = 320_000_000;
const PER_CUBE_NODES = 35_000_000;
const PER_ATTEMPT_NODES = 30_000_000;
const FALLBACK_NODES = 3_000_000;
// Do not try to improve a cube past this length.
const FLOOR_LEN = 17;

export const FACES = 'URFDLB';
const NFACES = 6;
const NMOVES = 18;
// Phase-2 moves: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const MOVE2_INDEX = new Int8Array(NMOVES).fill(-1);
for (let i = 0; i < MOVES2.length; i++) MOVE2_INDEX[MOVES2[i]] = i;
const moveFace = (m: number): number => (m / 3) | 0;
const moveName = (m: number): string => FACES[moveFace(m)] + ['', '2', "'"][m % 3];

// Moves allowed after a move of face `last` (6 = none yet): never the same
// face twice running, and opposite faces only in the order U D, R L, F B
// (U then D is the same cube as D then U, so one order suffices).
function allowedMoves(last: number, phase2: boolean): number[] {
  const pool = phase2 ? MOVES2 : [...Array(NMOVES).keys()];
  const out: number[] = [];
  for (const m of pool) {
    const f = moveFace(m);
    if (last !== 6 && (f === last || f === last - 3)) continue;
    out.push(m);
  }
  return out;
}
const NEXT1: number[][] = [];
const NEXT2: number[][] = [];
for (let last = 0; last <= 6; last++) {
  NEXT1.push(allowedMoves(last, false));
  NEXT2.push(allowedMoves(last, true));
}

// ------------------------------------------------------------------ combinatorics
const CNK: number[][] = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) {
    if (k < 0 || k > n) CNK[n][k] = 0;
    else if (k === 0 || k === n) CNK[n][k] = 1;
    else CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k];
  }
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];

// Lehmer-code rank of a permutation `a` of distinct values 0..n-1.
function permRank(a: number[]): number {
  let r = 0;
  for (let i = 0; i < a.length; i++) {
    let smaller = 0;
    for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) smaller++;
    r += smaller * FACT[a.length - 1 - i];
  }
  return r;
}
// Inverse: fill `out` with the permutation of 0..n-1 of rank `r`.
function permUnrank(r: number, n: number, out: number[]): void {
  const avail: number[] = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = (r / f) | 0;
    r -= k * f;
    out[i] = avail.splice(k, 1)[0];
  }
}
// Rank of a sorted position set `p` (k positions among n): sum of C(p[t], t+1).
function combRank(p: number[]): number {
  let r = 0;
  for (let t = 0; t < p.length; t++) r += CNK[p[t]][t + 1];
  return r;
}
// Inverse: fill `out` (k entries, ascending) with the position set of rank `r`.
function combUnrank(r: number, k: number, out: number[]): void {
  for (let t = k - 1; t >= 0; t--) {
    let p = t;
    while (CNK[p + 1][t + 1] <= r) p++;
    out[t] = p;
    r -= CNK[p][t + 1];
  }
}
// Combination rank counted from the END of the position range (the kit's
// fromEnd convention for the slice coordinate): the set occupying the LAST
// k positions ranks 0, so the solved cube's slice arrangement is index 0.
// For a set p among n positions, rank the reversed set {n-1-p} instead.
function combRankEnd(p: number[], n: number): number {
  const q: number[] = [];
  for (let t = 0; t < p.length; t++) q.push(n - 1 - p[p.length - 1 - t]);
  return combRank(q);
}
function combUnrankEnd(r: number, k: number, n: number, out: number[]): void {
  const q: number[] = new Array(k);
  combUnrank(r, k, q);
  for (let t = 0; t < k; t++) out[k - 1 - t] = n - 1 - q[t];
}

// ------------------------------------------------------------------ cubie model
// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL
// DB FR FL BL BR (0..11). A state is cp/co/ep/eo; cp[to] is the cubie now
// sitting at position `to`, co[to] its twist (0..2), ep/eo likewise.
export interface Cubie {
  cp: number[];
  co: number[];
  ep: number[];
  eo: number[];
}
export function solvedCubie(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
// The six clockwise quarter turns, derived from the cube geometry: each
// entry says, for every position, which cubie moves there and how much its
// orientation changes. (Verified against the kit's ground-truth cube model
// by replaying random move sequences and comparing facelet strings.)
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const _cp = new Array(8);
const _co = new Array(8);
const _ep = new Array(12);
const _eo = new Array(12);
// Apply one quarter turn of `face` to `c` in place.
export function turnFace(c: Cubie, face: number): void {
  const b = BASIC[face];
  for (let to = 0; to < 8; to++) {
    const from = b.cp[to];
    _cp[to] = c.cp[from];
    _co[to] = (c.co[from] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const from = b.ep[to];
    _ep[to] = c.ep[from];
    _eo[to] = (c.eo[from] + b.eo[to]) % 2;
  }
  c.cp = _cp.slice();
  c.co = _co.slice();
  c.ep = _ep.slice();
  c.eo = _eo.slice();
}
// Apply move number m (face*3 + power: 0 quarter, 1 half, 2 counter-quarter).
export function applyMove(c: Cubie, m: number): void {
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(c, moveFace(m));
}
export function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// Facelet string, Kociemba order U R F D L B, nine facelets a face.
// CORNER_FACELET[i] lists the three facelet indices of corner position i in
// the order of CORNER_COLOR[i]; likewise for edges.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
export function toFacelets(c: Cubie): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  }
  return out.join('');
}
export function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ------------------------------------------------------------------ coordinates
// twist: corner orientation as a base-3 number over co[0..6] (2187 values).
// flip: edge orientation as a base-2 number over eo[0..10] (2048 values).
// slice (FRtoBR): where the four slice edges (FR FL BL BR) sit among the 12
//   edge positions and in what order: comb(495) * 24 + perm(24) = 11880.
// urf (URFtoDLF): where corners URF..DLF sit among the 8 corner positions
//   and in what order: comb(28) * 720 + perm(720) = 20160.
// urtoul: where edges UR UF UL sit among the 12 edge positions and in what
//   order: comb(220) * 6 + perm(6) = 1320. ubtodf: same for UB DR DF.
// urdf (URtoDF): where edges UR..DF sit among the 8 non-slice positions and
//   in what order: comb(28) * 720 + perm(720) = 20160; only meaningful on
//   cubes inside H, where those edges never leave the non-slice positions.
// parity: corner permutation parity (0 even, 1 odd).
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 11880;
const N_SLICE_COMB = 495;
const N_URF = 20160;
const N_URTOUL = 1320;
const N_URDF = 20160;
const N_SLICE_PERM = 24;

export function twistOf(c: Cubie): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + c.co[i];
  return v;
}
export function setTwist(c: Cubie, v: number): void {
  let parity = 0;
  for (let i = 6; i >= 0; i--) {
    c.co[i] = v % 3;
    parity += c.co[i];
    v = (v / 3) | 0;
  }
  c.co[7] = (3 - (parity % 3)) % 3;
}
export function flipOf(c: Cubie): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i];
  return v;
}
export function setFlip(c: Cubie, v: number): void {
  let parity = 0;
  for (let i = 10; i >= 0; i--) {
    c.eo[i] = v % 2;
    parity += c.eo[i];
    v = (v / 2) | 0;
  }
  c.eo[11] = (2 - (parity % 2)) % 2;
}
// Positions of the slice edges, ascending, and the slice edges there.
function sliceParts(c: Cubie): { pos: number[]; vals: number[] } {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let j = 0; j < 12; j++) {
    if (c.ep[j] >= 8) {
      pos.push(j);
      vals.push(c.ep[j] - 8);
    }
  }
  return { pos, vals };
}
export function sliceOf(c: Cubie): number {
  const { pos, vals } = sliceParts(c);
  return combRankEnd(pos, 12) * 24 + permRank(vals);
}
export function setSlice(c: Cubie, v: number): void {
  const perm = v % 24;
  const comb = (v / 24) | 0;
  const pos: number[] = [0, 0, 0, 0];
  combUnrankEnd(comb, 4, 12, pos);
  const order: number[] = [0, 0, 0, 0];
  permUnrank(perm, 4, order);
  const inSlice = new Set(pos);
  let t = 0;
  for (let j = 0; j < 12; j++) {
    if (inSlice.has(j)) {
      c.ep[j] = 8 + order[t++];
      c.eo[j] = 0;
    }
  }
  let e = 0;
  for (let j = 0; j < 12; j++) {
    if (!inSlice.has(j)) c.ep[j] = e++;
  }
}
export function sliceCombOf(c: Cubie): number {
  return combRankEnd(sliceParts(c).pos, 12);
}
export function setSliceComb(c: Cubie, comb: number): void {
  const pos: number[] = [0, 0, 0, 0];
  combUnrankEnd(comb, 4, 12, pos);
  const inSlice = new Set(pos);
  let t = 0;
  for (let j = 0; j < 12; j++) {
    if (inSlice.has(j)) {
      c.ep[j] = 8 + t++;
      c.eo[j] = 0;
    }
  }
  let e = 0;
  for (let j = 0; j < 12; j++) {
    if (!inSlice.has(j)) c.ep[j] = e++;
  }
}
export function urfOf(c: Cubie): number {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let j = 0; j < 8; j++) {
    if (c.cp[j] <= 5) {
      pos.push(j);
      vals.push(c.cp[j]);
    }
  }
  return combRank(pos) * 720 + permRank(vals);
}
export function setUrf(c: Cubie, v: number): void {
  const perm = v % 720;
  const comb = (v / 720) | 0;
  const pos: number[] = [0, 0, 0, 0, 0, 0];
  combUnrank(comb, 6, pos);
  const order: number[] = [0, 0, 0, 0, 0, 0];
  permUnrank(perm, 6, order);
  const inSet = new Set(pos);
  let t = 0;
  for (let j = 0; j < 8; j++) {
    if (inSet.has(j)) {
      c.cp[j] = order[t++];
      c.co[j] = 0;
    }
  }
  let k = 6;
  for (let j = 0; j < 8; j++) {
    if (!inSet.has(j)) c.cp[j] = k++;
  }
}
// Edges lo..hi (3 of them) among the 12 positions: comb(220)*6+perm(6).
export function edgeTrioOf(c: Cubie, lo: number, hi: number): number {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let j = 0; j < 12; j++) {
    if (c.ep[j] >= lo && c.ep[j] <= hi) {
      pos.push(j);
      vals.push(c.ep[j] - lo);
    }
  }
  return combRank(pos) * 6 + permRank(vals);
}
export function setEdgeTrio(c: Cubie, lo: number, hi: number, v: number): void {
  const perm = v % 6;
  const comb = (v / 6) | 0;
  const pos: number[] = [0, 0, 0];
  combUnrank(comb, 3, pos);
  const order: number[] = [0, 0, 0];
  permUnrank(perm, 3, order);
  const inSet = new Set(pos);
  let t = 0;
  for (let j = 0; j < 12; j++) {
    if (inSet.has(j)) {
      c.ep[j] = lo + order[t++];
      c.eo[j] = 0;
    }
  }
  let e = 0;
  for (let j = 0; j < 12; j++) {
    if (!inSet.has(j)) {
      while (e >= lo && e <= hi) e++;
      c.ep[j] = e++;
    }
  }
}
// URtoDF: only valid inside H (edges 0..5 within positions 0..7).
export function urdfOf(c: Cubie): number {
  const pos: number[] = [];
  const vals: number[] = [];
  for (let j = 0; j < 8; j++) {
    if (c.ep[j] <= 5) {
      pos.push(j);
      vals.push(c.ep[j]);
    }
  }
  return combRank(pos) * 720 + permRank(vals);
}
export function setUrdf(c: Cubie, v: number): void {
  const perm = v % 720;
  const comb = (v / 720) | 0;
  const pos: number[] = [0, 0, 0, 0, 0, 0];
  combUnrank(comb, 6, pos);
  const order: number[] = [0, 0, 0, 0, 0, 0];
  permUnrank(perm, 6, order);
  const inSet = new Set(pos);
  let t = 0;
  for (let j = 0; j < 8; j++) {
    if (inSet.has(j)) {
      c.ep[j] = order[t++];
      c.eo[j] = 0;
    }
  }
  let e = 6;
  for (let j = 0; j < 8; j++) {
    if (!inSet.has(j)) c.ep[j] = e++;
  }
  for (let j = 8; j < 12; j++) c.ep[j] = j;
}
export function cornerParity(c: Cubie): number {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}
// A quarter turn is an odd corner permutation, a half turn even.
const parityAfter = (p: number, m: number): number => (m % 3 === 1 ? p : 1 - p);

// ------------------------------------------------------------------ tables
interface Tables {
  twistMove: Int32Array;
  flipMove: Int32Array;
  sliceMove: Int32Array;
  sliceCombMove: Int32Array;
  urfMove: Int32Array;
  urtoulMove: Int32Array;
  ubtodfMove: Int32Array;
  urdfMove: Int32Array; // phase-2 moves only: 20160 x 10
  sliceTwist: Uint8Array;
  sliceFlip: Uint8Array;
  sliceUrfParity: Uint8Array;
  sliceUrdfParity: Uint8Array;
  merge: Int32Array; // 336 x 336 -> URtoDF, -1 when the trios clash
}

// Build a move table: for every value of a coordinate, the value after each
// of the 18 moves. A coordinate's future depends only on its present value,
// so setting it alone on a solved cube is enough to read the transition.
function buildMoveTable(
  size: number,
  set: (c: Cubie, v: number) => void,
  get: (c: Cubie) => number,
  moves: number[] = [...Array(NMOVES).keys()],
): Int32Array {
  const table = new Int32Array(size * moves.length);
  const c = solvedCubie();
  for (let i = 0; i < size; i++) {
    set(c, i);
    for (const f of [0, 1, 2, 3, 4, 5]) {
      for (let k = 0; k < 3; k++) {
        turnFace(c, f);
        const m = f * 3 + k;
        const col = moves.indexOf(m);
        if (col >= 0) table[i * moves.length + col] = get(c);
      }
      turnFace(c, f); // fourth turn restores the set state
    }
  }
  return table;
}

// Breadth-first pruning table: min moves from every combined coordinate
// value to 0, over the given moves. Queue BFS, each entry settled once.
function buildPruning(size: number, moves: number[], next: (i: number, m: number) => number): Uint8Array {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue: number[] = [0];
  for (let head = 0; head < queue.length; head++) {
    const i = queue[head];
    const d = table[i] + 1;
    for (const m of moves) {
      const j = next(i, m);
      if (table[j] === 255) {
        table[j] = d;
        queue.push(j);
      }
    }
  }
  return table;
}

export function buildTables(): Tables {
  const twistMove = buildMoveTable(N_TWIST, setTwist, twistOf);
  const flipMove = buildMoveTable(N_FLIP, setFlip, flipOf);
  const sliceMove = buildMoveTable(N_SLICE, setSlice, sliceOf);
  const sliceCombMove = buildMoveTable(N_SLICE_COMB, setSliceComb, sliceCombOf);
  const urfMove = buildMoveTable(N_URF, setUrf, urfOf);
  const urtoulMove = buildMoveTable(N_URTOUL, (c, v) => setEdgeTrio(c, 0, 2, v), (c) => edgeTrioOf(c, 0, 2));
  const ubtodfMove = buildMoveTable(N_URTOUL, (c, v) => setEdgeTrio(c, 3, 5, v), (c) => edgeTrioOf(c, 3, 5));
  const urdfMove = buildMoveTable(N_URDF, setUrdf, urdfOf, MOVES2);

  const sliceTwist = buildPruning(N_SLICE_COMB * N_TWIST, [...Array(NMOVES).keys()], (i, m) => {
    const sc = i % N_SLICE_COMB;
    const tw = (i / N_SLICE_COMB) | 0;
    return twistMove[tw * NMOVES + m] * N_SLICE_COMB + sliceCombMove[sc * NMOVES + m];
  });
  const sliceFlip = buildPruning(N_SLICE_COMB * N_FLIP, [...Array(NMOVES).keys()], (i, m) => {
    const sc = i % N_SLICE_COMB;
    const fl = (i / N_SLICE_COMB) | 0;
    return flipMove[fl * NMOVES + m] * N_SLICE_COMB + sliceCombMove[sc * NMOVES + m];
  });
  // Phase-2 pruning tables: (corner/edge perm x slice perm x parity).
  const sliceUrfParity = buildPruning(N_SLICE_PERM * N_URF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE_PERM;
    const urf = (i / 2 / N_SLICE_PERM) | 0;
    return (urfMove[urf * NMOVES + m] * N_SLICE_PERM + sliceMove[slice * NMOVES + m]) * 2 + parityAfter(parity, m);
  });
  const sliceUrdfParity = buildPruning(N_SLICE_PERM * N_URDF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE_PERM;
    const urdf = (i / 2 / N_SLICE_PERM) | 0;
    const mi = MOVE2_INDEX[m];
    return (urdfMove[urdf * 10 + mi] * N_SLICE_PERM + sliceMove[slice * NMOVES + m]) * 2 + parityAfter(parity, m);
  });

  // Merge the two edge trios into URtoDF (valid inside H, where both trios
  // live in the eight non-slice positions, so their indices are < 336).
  const merge = new Int32Array(336 * 336).fill(-1);
  const a = solvedCubie();
  const b = solvedCubie();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      setEdgeTrio(a, 0, 2, x);
      setEdgeTrio(b, 3, 5, y);
      // The trios merge only when they claim disjoint positions.
      let clash = false;
      for (let j = 0; j < 12; j++) {
        if (a.ep[j] <= 2 && b.ep[j] >= 3 && b.ep[j] <= 5) clash = true;
      }
      if (clash) continue;
      // Combine: edges 0..2 from a, edges 3..5 from b, edges 6..7 fill the
      // two remaining non-slice positions in order; the slice positions keep
      // their solved edges (urdfOf only reads positions 0..7).
      const combined = solvedCubie();
      let rest = 6;
      for (let j = 0; j < 8; j++) {
        if (a.ep[j] <= 2) combined.ep[j] = a.ep[j];
        else if (b.ep[j] >= 3 && b.ep[j] <= 5) combined.ep[j] = b.ep[j];
        else combined.ep[j] = rest++;
      }
      merge[x * 336 + y] = urdfOf(combined);
    }
  }
  return {
    twistMove, flipMove, sliceMove, sliceCombMove, urfMove, urtoulMove, ubtodfMove, urdfMove,
    sliceTwist, sliceFlip, sliceUrfParity, sliceUrdfParity, merge,
  };
}

// ------------------------------------------------------------------ search
interface SearchCtx {
  t: Tables;
  nodes: number;
  limit: number; // absolute node cap for this attempt
  stop: boolean;
  path: Int8Array; // moves of the solution being built
  foundLen: number;
  best: number[] | null; // best solution found in this attempt
  bestLen: number; // its length + 1 is the bound a better solution must beat
  first: boolean; // stop at the first solution instead of improving it
  start: { flip: number; twist: number; slice: number; urf: number; urtoul: number; ubtodf: number; parity: number };
}

function dist1(ctx: SearchCtx, flip: number, twist: number, slice: number): number {
  const sc = ((slice / N_SLICE_PERM) | 0);
  const a = ctx.t.sliceFlip[flip * N_SLICE_COMB + sc];
  const b = ctx.t.sliceTwist[twist * N_SLICE_COMB + sc];
  return a > b ? a : b;
}
function dist2(ctx: SearchCtx, urdf: number, urf: number, slice: number, parity: number): number {
  const a = ctx.t.sliceUrdfParity[(urdf * N_SLICE_PERM + slice) * 2 + parity];
  const b = ctx.t.sliceUrfParity[(urf * N_SLICE_PERM + slice) * 2 + parity];
  return a > b ? a : b;
}

// Phase 2: iterative deepening inside H, from d2min up to the moves left.
function phase2(ctx: SearchCtx, d1: number, d2max: number, urdf: number, urf: number, slice: number, parity: number, last: number): boolean {
  const dmin = dist2(ctx, urdf, urf, slice, parity);
  if (dmin > d2max) return false;
  for (let d2 = dmin; d2 <= d2max; d2++) {
    if (dfs2(ctx, d1, 0, d2, urdf, urf, slice, parity, last)) {
      ctx.foundLen = d1 + d2;
      return true;
    }
    if (ctx.stop) return false;
  }
  return false;
}
function dfs2(ctx: SearchCtx, d1: number, depth: number, togo: number, urdf: number, urf: number, slice: number, parity: number, last: number): boolean {
  if (++ctx.nodes > ctx.limit) {
    ctx.stop = true;
    return false;
  }
  const d = dist2(ctx, urdf, urf, slice, parity);
  if (d > togo) return false;
  if (togo === 0) return true;
  const next = NEXT2[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    ctx.path[d1 + depth] = m;
    const mi = MOVE2_INDEX[m];
    if (
      dfs2(
        ctx, d1, depth + 1, togo - 1,
        ctx.t.urdfMove[urdf * 10 + mi],
        ctx.t.urfMove[urf * NMOVES + m],
        ctx.t.sliceMove[slice * NMOVES + m],
        parityAfter(parity, m),
        moveFace(m),
      )
    ) return true;
    if (ctx.stop) return false;
  }
  return false;
}

// A phase-1 move that is itself a phase-2 move: a prefix ending in one is
// skipped, since the same solution is found with that move counted as the
// first phase-2 move of the one-shorter prefix.
const IN_MOVES2 = new Uint8Array(NMOVES);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// Run phase 2 for a phase-1 prefix of length d1 that landed in H: replay
// the prefix to recover the phase-2 coordinates, then search phase 2 for
// a total under bestLen. Records any solution found.
function startPhase2(ctx: SearchCtx, d1: number, slice: number, parity: number, last: number): void {
  if (d1 > 0 && IN_MOVES2[ctx.path[d1 - 1]]) return;
  let urf = ctx.start.urf;
  let urtoul = ctx.start.urtoul;
  let ubtodf = ctx.start.ubtodf;
  for (let i = 0; i < d1; i++) {
    const m = ctx.path[i];
    urf = ctx.t.urfMove[urf * NMOVES + m];
    urtoul = ctx.t.urtoulMove[urtoul * NMOVES + m];
    ubtodf = ctx.t.ubtodfMove[ubtodf * NMOVES + m];
  }
  const urdf = ctx.t.merge[urtoul * 336 + ubtodf];
  if (urdf < 0) return;
  if (phase2(ctx, d1, ctx.bestLen - d1 - 1, urdf, urf, slice % N_SLICE_PERM, parity, last)) {
    ctx.best = Array.from(ctx.path.subarray(0, ctx.foundLen));
    ctx.bestLen = ctx.foundLen;
    if (ctx.first) ctx.stop = true;
  }
}

// Phase 1: enumerate every prefix of exactly `togo` more moves that lands
// in H, running phase 2 for each. Pruned by the phase-1 distance tables.
function phase1(ctx: SearchCtx, depth: number, togo: number, flip: number, twist: number, slice: number, parity: number, last: number): void {
  if (++ctx.nodes > ctx.limit) {
    ctx.stop = true;
    return;
  }
  if (dist1(ctx, flip, twist, slice) > togo) return;
  if (togo === 0) {
    startPhase2(ctx, depth, slice, parity, last);
    return;
  }
  const next = NEXT1[last];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    ctx.path[depth] = m;
    phase1(
      ctx, depth + 1, togo - 1,
      ctx.t.flipMove[flip * NMOVES + m],
      ctx.t.twistMove[twist * NMOVES + m],
      ctx.t.sliceMove[slice * NMOVES + m],
      parityAfter(parity, m),
      moveFace(m),
    );
    if (ctx.stop) return;
  }
}

// One attempt: find the best solution of at most `maxLength` moves within
// `nodeCap` nodes. With `first` it stops at the first solution found;
// otherwise it keeps searching for shorter ones until the cap is spent.
// Returns the best solution found, or null when the cap ran out first.
export function attemptSolve(t: Tables, cube: Cubie, maxLength: number, nodeCap: number, first: boolean, spent: { n: number }): number[] | null {
  const ctx: SearchCtx = {
    t,
    nodes: 0,
    limit: nodeCap,
    stop: false,
    path: new Int8Array(64),
    foundLen: 0,
    best: null,
    bestLen: maxLength + 1,
    first,
    start: {
      flip: flipOf(cube),
      twist: twistOf(cube),
      slice: sliceOf(cube),
      urf: urfOf(cube),
      urtoul: edgeTrioOf(cube, 0, 2),
      ubtodf: edgeTrioOf(cube, 3, 5),
      parity: cornerParity(cube),
    },
  };
  for (let d1 = 0; d1 < ctx.bestLen && !ctx.stop; d1++) {
    phase1(ctx, 0, d1, ctx.start.flip, ctx.start.twist, ctx.start.slice, ctx.start.parity, 6);
  }
  spent.n += ctx.nodes;
  return ctx.best;
}

// Solve one cube: a fast fallback (<=22), then exactly one improvement
// round (a second round buys nothing — measured on the practice set).
// `spent` tracks nodes used across the whole set so far; `globalLeft` is
// the remaining global budget.
function solveCube(t: Tables, cube: Cubie, spent: { n: number }, globalLeft: () => number): number[] {
  const cubeStart = spent.n;
  let best = attemptSolve(t, cube, 22, FALLBACK_NODES, true, spent);
  if (best === null) best = attemptSolve(t, cube, 24, FALLBACK_NODES * 4, true, spent);
  if (best === null) best = attemptSolve(t, cube, 26, FALLBACK_NODES * 8, true, spent);
  if (best === null) return []; // last resort: a valid (empty) answer
  if (best.length > FLOOR_LEN && globalLeft() > 0 && spent.n - cubeStart < PER_CUBE_NODES) {
    const cap = Math.min(PER_ATTEMPT_NODES, globalLeft(), PER_CUBE_NODES - (spent.n - cubeStart));
    const shorter = attemptSolve(t, cube, best.length - 1, cap, false, spent);
    if (shorter !== null && shorter.length < best.length) best = shorter;
  }
  return best;
}

// ------------------------------------------------------------------ driver
function main(): void {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const t = buildTables();
  const spent = { n: 0 };
  const globalLeft = (): number => TOTAL_NODES - spent.n;
  for (const id of readdirSync(I).sort()) {
    let moves: number[] = [];
    try {
      const cube = fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
      if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
      moves = solveCube(t, cube, spent, globalLeft);
    } catch {
      moves = [];
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

const isMain =
  process.argv[1] != null && import.meta.url === pathToFileURL(process.argv[1]).href;
if (isMain) main();
