/-
The two diagrams from which the companions of blown grids are built.
-/
import Canon.Lemmas.Burau.ListUnit
import Canon.Lemmas.Grid.BraidWord
import Canon.Lemmas.Grid.Weight.CompanionSum

/-!
# The blocks of the companions

Two grid diagrams of knots with trivial Alexander polynomial: a first diagram with the corner
that companions need and a block for the block sums.  The braid of each has six strands, and the
determinant of its reduced Burau matrix less one is computed on coefficient lists.  Exchanged,
both have framing zero and top state of Alexander function one.

## Main definitions

* `Grid.companionFirst`, `Grid.companionBlock`: the two diagrams.

## Main results

* `Grid.isUnit_alexander_companionFirst`, `Grid.isUnit_alexander_companionBlock`.
* `Grid.companionFirst_framing`, `Grid.companionBlock_framing`,
  `Grid.one_le_totalAlexander_companionBlock`.

This file contains lemmas and auxiliary definitions for them only.
-/

namespace Grid

open GridConcordance (swapMarks)

/-- The first diagram. -/
def companionFirst : Diagram 14 :=
  ⟨⟨![0, 5, 2, 10, 12, 6, 4, 1, 9, 13, 7, 8, 11, 3],
      ![0, 7, 2, 13, 6, 1, 5, 10, 11, 8, 3, 12, 4, 9],
      by decide +kernel, by decide +kernel⟩,
    ⟨![1, 0, 9, 3, 11, 12, 8, 7, 5, 6, 10, 2, 4, 13],
      ![1, 0, 11, 3, 12, 8, 9, 7, 6, 2, 10, 4, 5, 13],
      by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- The block. -/
def companionBlock : Diagram 13 :=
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
theorem companionFirst_comp_eq : ∀ i j, companionFirst.comp i = companionFirst.comp j :=
  comp_eq_of_forall_pow _ (by decide +kernel)

/-- The block is of a knot. -/
theorem companionBlock_comp_eq : ∀ i j, companionBlock.comp i = companionBlock.comp j :=
  comp_eq_of_forall_pow _ (by decide +kernel)

/-- The Alexander polynomial of the braid of the first diagram is a unit. -/
theorem isUnit_alexander_companionFirst :
    IsUnit (Burau.alexander (Braid.BraidGroup.mk companionFirst.braidStrands
      (FreeGroup.mk companionFirst.braidWord))) :=
  Burau.isUnit_alexander_of_polyEqv (by decide +kernel) _ 61 (s := -1) (by decide)
    (by decide +kernel)

/-- The Alexander polynomial of the braid of the block is a unit. -/
theorem isUnit_alexander_companionBlock :
    IsUnit (Burau.alexander (Braid.BraidGroup.mk companionBlock.braidStrands
      (FreeGroup.mk companionBlock.braidWord))) :=
  Burau.isUnit_alexander_of_polyEqv (by decide +kernel) _ 61 (s := -1) (by decide)
    (by decide +kernel)

/-- The exchanged first diagram has framing zero. -/
theorem companionFirst_framing :
    (∑ i, if companionFirst.X i < companionFirst.O i then (1 : ℤ) else 0) -
      (∑ i, if companionFirst.next i < i then (1 : ℤ) else 0) + 1 =
        2 * (swapMarks companionFirst).totalAlexander (swapMarks companionFirst).topState := by
  rw [Diagram.two_mul_totalAlexander_topState _
    (comp_eq_of_forall_pow _ (by decide +kernel))]
  decide +kernel

/-- The exchanged block has framing zero. -/
theorem companionBlock_framing :
    (∑ i, if companionBlock.X i < companionBlock.O i then (1 : ℤ) else 0) -
      (∑ i, if companionBlock.next i < i then (1 : ℤ) else 0) + 1 =
        2 * (swapMarks companionBlock).totalAlexander (swapMarks companionBlock).topState := by
  rw [Diagram.two_mul_totalAlexander_topState _
    (comp_eq_of_forall_pow _ (by decide +kernel))]
  decide +kernel

/-- The exchanged block has positive top value. -/
theorem one_le_totalAlexander_companionBlock :
    1 ≤ (swapMarks companionBlock).totalAlexander (swapMarks companionBlock).topState := by
  have h := Diagram.two_mul_totalAlexander_topState (swapMarks companionBlock)
    (comp_eq_of_forall_pow _ (by decide +kernel))
  have h2 : 2 ≤ 2 * (swapMarks companionBlock).totalAlexander
      (swapMarks companionBlock).topState := by
    rw [h]
    decide +kernel
  omega

end Grid
