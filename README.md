# Erdős problem 159: the girth-5 form is equivalent

**Erdős problem 159 (R(C4,K_t) = O(t^(2-c))?, $100) stays open.** This folder
does not solve it.

## What is here

* **Theorem 1 (Lean-checked).** Two statements are equivalent:
  - "∃ eps > 0: every large n-vertex graph without C3 and C4 has an
    independent set of size >= n^(1/2+eps)";
  - the same statement for all C4-free graphs, which is the independence
    form of problem 159.

  So the triangles do not matter. In Ramsey terms:

      r({C3,C4},K_t) <= R(C4,K_t) <= r({C3,C4}, K_{O(t log t)}).

* **Lemma 1 (Lean-checked).** This is the key step. In a C4-free graph the
  triangles are edge-disjoint. Deleting a suitable edge from each triangle
  gives a graph of girth >= 5 whose independence number has grown by at most
  a factor O(log n).
  - The proof counts the 3^(#triangles) choices.
  - It then applies Turán's bound and a union bound.
* **Corollary 2.** Problem 159 (or (H)) implies alpha >= q^(1+eps) for every
  polarity graph of every projective plane of order q. This is a weak form of
  an open conjecture of Tait and Timmons.
* **Theorems 2, 2' and Corollaries 3, 4 (paper proofs, spot-checked).** These
  describe a counterexample to the girth-5 form. If alpha < n^(1/2+delta):
  - there are at least n^(5/2-5delta)/700 five-cycles;
  - all but n^(1-gamma) vertices lie on n^(3/2-5delta-4gamma)/c of them;
  - the link of a typical vertex is dense up to a factor n^(-8delta).

  Consequently, the girth-5 form holds for graphs with few five-cycles, or
  with many pentagon-poor vertices.

## Files

| file | content |
|---|---|
| `PROOF.md` | statements, known results, proofs, where the approaches break |
| `lean/E159.lean` | Lean 4 / Mathlib proof of Lemma 1 and Theorem 1 (no `sorry`; axioms: propext, Classical.choice, Quot.sound) |
| `check.py` | from-scratch checker (exact integers; OR-tools CP-SAT for independence numbers) |
| `check_output.txt` | its output (ends with "ALL CHECKS PASSED") |

## How to check

* `python check.py` (needs Python 3 with `ortools`; runs in about half a
  minute).
* Lean 4.37.1, Mathlib v4.37.1: `cd lean`, `lake exe cache get`, `lake build`.
  The last lines print the axioms of `E159.lemma1`, `E159.lemma1_indepNum`
  and `E159.H_iff_H4`.

## Status and attribution

* Found, written and formalised by Claude (Anthropic) at the request of Ivaj.
  No human mathematician has checked it. Corrections are welcome in the issues.
* Problem 159 is open. The bounds are Spencer (lower) and Szemerédi /
  Caro–Li–Rousseau–Zhang (upper).
* The reduction in Lemma 1 was not found in the literature we searched. It is
  elementary and may be folklore.
* The pentagon theorems use the classical second-neighbourhood argument,
  which goes back to Erdős's n^(2/3) bound for graphs without C3, C4 and C5,
  combined with Turán's theorem.
