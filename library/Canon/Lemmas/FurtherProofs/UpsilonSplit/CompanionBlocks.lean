/-
The two diagrams from which the companions of blown grids are built.
-/
import Canon.Lemmas.Grid.BraidWord
import Canon.Lemmas.Grid.Weight.CompanionSum
import Canon.Lemmas.FurtherProofs.UpsilonSplit.TabulatedAlexander

/-!
# The blocks of the companions

Two grid diagrams of knots with trivial Alexander polynomial: a first diagram with the corner
that companions need and a block for the block sums.  The braid of each has six strands.  Its
reduced Burau matrix less one is `t ^ 11` times a table of short polynomials, whose determinant is
`-t ^ 6 (1 + t + ⋯ + t ^ 5)`.  Exchanged, both have framing zero, and the block has top state of
Alexander function at least one.

## Main definitions

* `FurtherProofs.UpsilonSplit.firstDiagram`, `FurtherProofs.UpsilonSplit.blockDiagram`: the two
  diagrams.

## Main results

* `FurtherProofs.UpsilonSplit.isUnit_alexander_firstDiagram`,
  `FurtherProofs.UpsilonSplit.isUnit_alexander_blockDiagram`.
* `FurtherProofs.UpsilonSplit.firstDiagram_framing`,
  `FurtherProofs.UpsilonSplit.blockDiagram_framing`,
  `FurtherProofs.UpsilonSplit.one_le_totalAlexander_blockDiagram`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Grid
open GridConcordance (swapMarks)

namespace FurtherProofs.UpsilonSplit

/-- The first diagram. -/
def firstDiagram : Diagram 14 :=
  ⟨⟨![0, 5, 2, 10, 12, 6, 4, 1, 9, 13, 7, 8, 11, 3],
      ![0, 7, 2, 13, 6, 1, 5, 10, 11, 8, 3, 12, 4, 9],
      by decide +kernel, by decide +kernel⟩,
    ⟨![1, 0, 9, 3, 11, 12, 8, 7, 5, 6, 10, 2, 4, 13],
      ![1, 0, 11, 3, 12, 8, 9, 7, 6, 2, 10, 4, 5, 13],
      by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- The block. -/
def blockDiagram : Diagram 13 :=
  ⟨⟨![7, 2, 9, 5, 6, 3, 8, 4, 12, 1, 11, 10, 0], ![12, 9, 1, 5, 7, 3, 4, 0, 6, 2, 11, 10, 8],
      by decide +kernel, by decide +kernel⟩,
    ⟨![0, 8, 4, 1, 11, 7, 5, 10, 6, 9, 2, 3, 12], ![0, 3, 10, 11, 2, 6, 8, 5, 1, 9, 7, 4, 12],
      by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- All columns on one component, from the orbit of the first. -/
private theorem comp_eq_of_forall_pow {N : ℕ} [NeZero N] (G : Diagram N)
    (h : ∀ j : Fin N, ∃ a : Fin N, (G.next ^ (a : ℕ)) 0 = j) (i j : Fin N) :
    G.comp i = G.comp j := by
  have h' : ∀ j, G.comp 0 = G.comp j := fun j => by
    obtain ⟨a, ha⟩ := h j
    exact Quotient.sound ⟨((a : ℕ) : ℤ), by rw [zpow_natCast]; exact ha⟩
  rw [← h' i, ← h' j]

/-- The first diagram is of a knot. -/
theorem firstDiagram_comp_eq : ∀ i j, firstDiagram.comp i = firstDiagram.comp j :=
  comp_eq_of_forall_pow _ (by decide +kernel)

/-- The block is of a knot. -/
theorem blockDiagram_comp_eq : ∀ i j, blockDiagram.comp i = blockDiagram.comp j :=
  comp_eq_of_forall_pow _ (by decide +kernel)

/-- The reduced Burau matrix of the braid of the first diagram, less one and over `t ^ 11`. -/
private def firstTable : List (List (List ℤ)) :=
  [[[0, 0, -1], [0, 0, -1, 2, -1], [-2, 2, 0, -2, 1], [0, 3, -5, 4, -1], [0, -2, 4, -3, 1]],
   [[0, 1, -1, 0, 1], [0, -1, -2, 3, -2], [-3, 4, -1, -2, 2], [0, 4, -8, 7, -3], [0, -3, 6, -5, 2]],
   [[0, 0, 0, 0, 1], [0, 0, 0, 0, 0, -1], [0, -1, 0, 0, 0, 1], [0, 0, 0, -1, 1, -1],
    [0, 0, 0, 1, -1, 1]],
   [[0, 0, -1, 2, -1], [0, 0, 1, 0, -3, 3, -1], [1, 0, -4, 3, 2, -3, 1], [0, -2, -1, 6, -9, 5, -1],
    [0, 1, 1, -5, 7, -4, 1]],
   [[], [0, 0, 1, -1, 1], [1, -2, 0, 1, -1], [0, -2, 4, -3, 1], [0, 1, -3, 2, -1]]]

/-- The reduced Burau matrix of the braid of the block, less one and over `t ^ 11`. -/
private def blockTable : List (List (List ℤ)) :=
  [[[0, 0, 0, -2, 2, -1], [0, 0, -1, 1, 1, -2, 1], [-1, 1, 2, -3, 0, 2, -1],
    [2, -1, -3, 4, 0, -2, 1], [-1, 0, 2, 0, -3, 3, -1]],
   [[0, 1, -1, -1, 2, -1], [0, -1, -1, 1, 0, -2, 1], [-1, 2, 1, -3, 1, 2, -1],
    [2, -2, -2, 4, -1, -2, 1], [-1, 0, 2, -1, -2, 3, -1]],
   [[0, 0, -1, 2, -2, 2, -1], [0, 0, 0, 0, -1, 1, -2, 1], [0, 0, -1, 1, -1, 0, 2, -1],
    [0, -1, 1, -2, 2, 0, -2, 1], [0, 0, 1, -1, 2, -3, 3, -1]],
   [[0, 0, 0, 0, 1, -1], [0, 0, 0, 0, 0, -1, 1], [0, 1, 0, -1, 1, 1, -1],
    [0, -2, -1, 2, -1, -1, 1], [0, 1, 0, 0, -1, 2, -1]],
   [[0, 0, 0, -1, 1, -1], [0, 0, 0, 0, 1, -1, 1], [0, 0, 1, -1, 0, 1, -1], [0, 0, -2, 2, 0, -1, 1],
    [0, -1, 0, 1, -2, 2, -1]]]

/-- The Alexander polynomial of the braid of the first diagram is a unit. -/
theorem isUnit_alexander_firstDiagram :
    IsUnit (Burau.alexander (Braid.BraidGroup.mk firstDiagram.braidStrands
      (FreeGroup.mk firstDiagram.braidWord))) :=
  isUnit_alexander_of_table (by decide +kernel) _ 11 6 (s := -1) (by decide) firstTable
    (by decide +kernel) (by decide +kernel)

/-- The Alexander polynomial of the braid of the block is a unit. -/
theorem isUnit_alexander_blockDiagram :
    IsUnit (Burau.alexander (Braid.BraidGroup.mk blockDiagram.braidStrands
      (FreeGroup.mk blockDiagram.braidWord))) :=
  isUnit_alexander_of_table (by decide +kernel) _ 11 6 (s := -1) (by decide) blockTable
    (by decide +kernel) (by decide +kernel)

/-- The exchanged first diagram has framing zero. -/
theorem firstDiagram_framing :
    (∑ i, if firstDiagram.X i < firstDiagram.O i then (1 : ℤ) else 0) -
      (∑ i, if firstDiagram.next i < i then (1 : ℤ) else 0) + 1 =
        2 * (swapMarks firstDiagram).totalAlexander (swapMarks firstDiagram).topState := by
  rw [Diagram.two_mul_totalAlexander_topState _
    (comp_eq_of_forall_pow _ (by decide +kernel))]
  decide +kernel

/-- The exchanged block has framing zero. -/
theorem blockDiagram_framing :
    (∑ i, if blockDiagram.X i < blockDiagram.O i then (1 : ℤ) else 0) -
      (∑ i, if blockDiagram.next i < i then (1 : ℤ) else 0) + 1 =
        2 * (swapMarks blockDiagram).totalAlexander (swapMarks blockDiagram).topState := by
  rw [Diagram.two_mul_totalAlexander_topState _
    (comp_eq_of_forall_pow _ (by decide +kernel))]
  decide +kernel

/-- The exchanged block has positive top value. -/
theorem one_le_totalAlexander_blockDiagram :
    1 ≤ (swapMarks blockDiagram).totalAlexander (swapMarks blockDiagram).topState := by
  have h := Diagram.two_mul_totalAlexander_topState (swapMarks blockDiagram)
    (comp_eq_of_forall_pow _ (by decide +kernel))
  have h2 : 2 ≤ 2 * (swapMarks blockDiagram).totalAlexander
      (swapMarks blockDiagram).topState := by
    rw [h]
    decide +kernel
  omega

end FurtherProofs.UpsilonSplit
