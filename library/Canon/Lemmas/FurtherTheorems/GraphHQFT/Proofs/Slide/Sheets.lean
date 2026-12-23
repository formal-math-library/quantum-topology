/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Halves

/-!
# The sheets over other halves of the arcs

The sheets of a cut graph go over the boxes of its coupons and over the halves of its arcs.  Over
other halves on the same lines they are other sheets, in which the motion to these halves ends.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Halves.sheet`: the sheets over other halves.
* `FurtherTheorems.GraphHQFT.CutGraph.Halves.cellFace`: the triangles on them.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.Halves.motion_sheet`: the motion ends in them.
-/

open Function Set Complex
open HQFTExterior (arcOuter couponOuter)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior
open scoped unitInterval Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}

namespace Halves

variable (H : Γ.Halves)

theorem isJoined_half (c : Fin Γ.coupons) (b : Bool) :
    IsJoined (Γ.coupon c) (fun j => H.half (Γ.sideArc c b j) b) b := by
  intro j s hs z hz
  have hp : (s, (cond b 0 1 : ℝ), z) ∈ halfBox b :=
    ⟨⟨hs, by cases b <;> norm_num, hz⟩, by cases b <;> norm_num⟩
  refine (H.foot_eq _ b _ hp rfl).trans (Eq.trans ?_ (Γ.isJoined_half c b j s hs z hz))
  show _ = Γ.half (Γ.sideArc c b j) b _
  by_cases ha : Γ.sideArc c b j ∈ Γ.cut
  · rw [Γ.half_of_mem ha]
    cases b <;> norm_num
  · exact (Γ.half_of_notMem ha b _).symm

/-- **A sheet over other halves of the arcs.** -/
def sheet (c : Fin Γ.coupons) (b : Bool) : C(couponPage (Γ.size c), W.W) :=
  ⟨fun z => sheetMap (Γ.size_pos c) (Γ.coupon c) (fun j => H.half (Γ.sideArc c b j) b) b z,
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_sheetMap (Γ.size_pos c)
      (Γ.continuousOn_coupon c) (fun _ => H.continuousOn _ b) (H.isJoined_half c b))⟩

/-- The triangles on the sheets over other halves of the arcs. -/
def cellFace (x : Γ.Cell) : C(stdSimplex ℝ (Fin 3), W.W) :=
  (H.sheet x.1 x.2.1).comp (stdFace (Γ.size_pos x.1) (cellTriangle x.2.2.1 x.2.2.2))

/-- About a slot a sheet is on a new half of an arc. -/
theorem sheet_of_lt (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    {j : Fin (Γ.size c)} (h : ‖(z : ℂ) - (j : ℕ)‖ < 1 / 20 + stripWidth / 2) :
    H.sheet c b z = H.half (Γ.sideArc c b j) b (tubeBox b (z - (j : ℕ))) :=
  sheetMap_of_lt (Γ.size_pos c) (Γ.coupon c) (fun j => H.half (Γ.sideArc c b j) b) b h

/-- Away from the slots a sheet is on the coupon. -/
theorem sheet_of_forall_le (c : Fin Γ.coupons) (b : Bool) {z : couponPage (Γ.size c)}
    (h : ∀ j : Fin (Γ.size c), 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (j : ℕ)‖) :
    H.sheet c b z = Γ.coupon c (pushBox (Γ.size_pos c) (narrowed (Γ.size c) z,
      sheetSign b * (couponRamp (Γ.size c) (narrowed (Γ.size c) z) / 8))) :=
  sheetMap_of_forall_le (Γ.size_pos c) (Γ.coupon c) (fun j => H.half (Γ.sideArc c b j) b) b h

variable {B : Set W.W} (hB : ∀ r, ∀ p ∈ arcOuter, Γ.thick r p ∈ B)
  (hB' : B ⊆ (⋃ r, Γ.thick r '' arcOuter) ∪
    ((⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W))

/-- **The motion ends in the sheets over the other halves.** -/
theorem motion_sheet (c : Fin Γ.coupons) (b : Bool) (z : couponPage (Γ.size c)) {y : B}
    (hy : (y : W.W) = Γ.sheet c b z) : (H.motion hB hB' (1, y) : W.W) = H.sheet c b z := by
  by_cases h : ∃ j : Fin (Γ.size c), ‖(z : ℂ) - (j : ℕ)‖ < 1 / 20 + stripWidth / 2
  · obtain ⟨j, hj⟩ := h
    exact (H.motion_half hB hB' _ b (tubeBox_mem_halfBox b (z.2.2.2 j) hj.le)
      (tubeBox_mem_arcOuter b (z.2.2.2 j) hj.le) (hy.trans (Γ.sheet_of_le c b hj.le))).trans
      (H.sheet_of_lt c b hj).symm
  · push Not at h
    have e := Γ.sheet_of_forall_le c b h
    rw [H.motion_eq_self hB hB' 1 (.inl (mem_iUnion.2 ⟨c, _, ?_, (hy.trans e).symm⟩)), hy, e]
    · exact (H.sheet_of_forall_le c b h).symm
    · exact (pushBox_sheet_mem_couponOuter _ b (narrowed_spec z.2 h).1).1

end Halves

end FurtherTheorems.GraphHQFT.CutGraph

end
