/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Page
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.HalfStrandVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.NearCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.PageCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Slits

/-!
# The labels on the slots of the pages of a graph

A page of a coupon of a cut graph is a row of slots. Labels on the triangulated surface give a cell
for each slot, and labels from the bottom to the top of the page between the slots.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.slotCell`: the cell of a slot.
* `FurtherTheorems.GraphHQFT.CutGraph.pageSides`: the labels between the slots.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.pageCells_sheet`: the cells of a page are those of its slots.
* `FurtherTheorems.GraphHQFT.CutGraph.pageSides_last`: the two pages of a coupon end at the same label.
* `FurtherTheorems.GraphHQFT.CutGraph.cellFace_sideMiddlePoint`: the labels on the triangles of a slot.
-/

open DefectTQFT DefectTQFT.TetraSystem FieldTheoryResults.DeltaSurface FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) {J I₀ : Type*} (χ : W.W → J) (s : W.W → I₀)
  (c : Fin Γ.coupons) (b : Bool)

/-- The cell of a slot of a page, with the labels and states on its triangles. -/
def slotCell (j : Fin (Γ.size c)) : FieldTheoryResults.CouponRows.Cell J I₀ :=
  ringCell (fun t l => χ (Γ.cellFace ⟨c, b, j, t⟩ (sideMiddlePoint l)))
    fun t => s (Γ.cellFace ⟨c, b, j, t⟩ stdSimplex.barycenter)

theorem pageCells_sheet : pageCells (Γ.size_pos c) (χ ∘ Γ.sheet c b) (s ∘ Γ.sheet c b) =
    List.ofFn (Γ.slotCell χ s c b) :=
  pageCells_eq_ringCell _ _ _

/-- The labels from the bottom to the top of a page, from left to right. -/
def pageSides : Fin (Γ.size c + 1) → J :=
  Fin.cons (χ (Γ.cellFace ⟨c, false, ⟨0, Γ.size_pos c⟩, 0⟩ (sideMiddlePoint 1))) fun j =>
    χ (Γ.cellFace ⟨c, b, j, 3⟩ (sideMiddlePoint 1))

theorem slotCell_side (j : Fin (Γ.size c)) :
    (Γ.slotCell χ s c b j).side = Γ.pageSides χ c b j.succ :=
  rfl

theorem pageSides_castSucc (j : Fin (Γ.size c)) :
    Γ.pageSides χ c b j.castSucc = χ (Γ.cellFace ⟨c, b, j, 0⟩ (sideMiddlePoint 1)) := by
  obtain ⟨i, hi⟩ := j
  cases i with
  | zero =>
    cases b
    · rfl
    · exact congrArg χ (Γ.sheet_first c false)
  | succ i => exact congrArg (χ ∘ Γ.sheet c b) (stdFace_gap (Γ.size_pos c) hi)

/-- The two pages of a coupon have the last side in common. -/
theorem pageSides_last :
    Γ.pageSides χ c false (Fin.last _) = Γ.pageSides χ c true (Fin.last _) := by
  have hn := Γ.size_pos c
  have hl : Fin.last (Γ.size c) = (⟨Γ.size c - 1, Nat.sub_one_lt hn.ne'⟩ : Fin _).succ :=
    Fin.ext (Nat.succ_pred_eq_of_pos hn).symm
  rw [hl]
  refine congrArg χ ?_
  have h : ∀ b, Γ.cellFace ⟨c, b, ⟨Γ.size c - 1, Nat.sub_one_lt hn.ne'⟩, 3⟩ (sideMiddlePoint 1) =
      Γ.sheetDouble c ((wholeSegment hn).innerGap [] (!b) (Fin.last _)).1.1 := fun b => by
    have h₁ := doublePoint_pageSide hn b ⟨Γ.size c - 1, Nat.sub_one_lt hn.ne'⟩ 3 1
    rw [show Fin.last (wholeSegment hn).size =
      (⟨Γ.size c - 1, Nat.sub_one_lt hn.ne'⟩ : Fin (wholeSegment hn).size).succ from hl]
    refine Eq.trans ?_ (congrArg (Γ.sheetDouble c) h₁)
    rw [sheetDouble_doublePoint, ← edgeMiddle_succAbove]
    rfl
  rw [h, h, (wholeSegment hn).innerGap_last]

theorem slitSide_sideArc_true (j : Fin (Γ.size c)) :
    Γ.slitSide (Γ.sideArc c b j) b true = Γ.cellFace ⟨c, b, j, 1⟩ (sideMiddlePoint 2) := by
  rw [Γ.slitSide_eq, foot_sideArc]
  rfl

theorem slitSide_sideArc_false (j : Fin (Γ.size c)) :
    Γ.slitSide (Γ.sideArc c b j) b false = Γ.cellFace ⟨c, b, j, 2⟩ (sideMiddlePoint 0) := by
  rw [Γ.slitSide_eq, foot_sideArc]
  rfl

/-- **The labels on the triangles of a slot** by the numbers of their sides. -/
theorem cellFace_sideMiddlePoint (j : Fin (Γ.size c)) (m : Fin 4) (l : Fin 3) :
    χ (Γ.cellFace ⟨c, b, j, m⟩ (sideMiddlePoint l)) =
      slotLabel (Γ.pageSides χ c b j.castSucc) (Γ.pageSides χ c b j.succ)
        (χ (Γ.slitSide (Γ.sideArc c b j) b true)) (χ (Γ.slitSide (Γ.sideArc c b j) b false))
        (Γ.slotCell χ s c b j) (ringSide m l) := by
  let e : Fin 8 → Fin 4 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (3, 0), (1, 2), (2, 0), (3, 2), (3, 1)]
  have he : ∀ n, ringSide (e n).1 (e n).2 = n := by decide
  have h : ∀ n, ringSide m l = n → χ (Γ.cellFace ⟨c, b, j, m⟩ (sideMiddlePoint l)) =
      χ (Γ.cellFace ⟨c, b, j, (e n).1⟩ (sideMiddlePoint (e n).2)) := fun n hn =>
    congrArg (χ ∘ Γ.sheet c b) (stdFace_eq_stdFace_iff.2
      (ring_sideMiddlePoint_eq_iff.2 (hn.trans (he n).symm)))
  rw [pageSides_castSucc, slitSide_sideArc_true, slitSide_sideArc_false, h _ rfl]
  generalize ringSide m l = n
  fin_cases n <;> rfl

end FurtherTheorems.GraphHQFT.CutGraph

end
