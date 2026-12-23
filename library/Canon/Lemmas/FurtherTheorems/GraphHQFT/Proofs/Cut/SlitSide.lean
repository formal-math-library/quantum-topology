/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSegment
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Meet

/-!
# The sides of the slits of a cut graph

The halves of the slit at an end of an arc are in the middle of the half of the arc there.  So the
two ends of an uncut arc have the same slit.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.slitSide_eq_half`: the middles of the halves of a slit.
* `FurtherTheorems.GraphHQFT.CutGraph.slitSide_of_notMem`: the slit of an uncut arc.
-/

open FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (number)
open DefectTQFT.TetraSystem (edgeMiddle map_edgeMiddle)

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The place of the middle of the upper or the lower half of the slit in the half of an arc. -/
def slitPlace (u : Bool) : ℝ × ℝ × ℝ :=
  (1 / 2 + 4 * (squared (slitOffset u (edgeMiddle 0 1))).re, 1 / 2,
    -8 * (squared (slitOffset u (edgeMiddle 0 1))).im)

theorem slitSide_eq_half (a : Γ.Arc) (e u : Bool) :
    Γ.slitSide a e u = Γ.half a e (slitPlace u) := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have ha : Γ.sideArc (Γ.foot a e).1 e (Γ.foot a e).2 = a := by
    cases e
    exacts [rfl, Γ.perm.symm_apply_apply a]
  have main : ∀ (b : Bool) (m : Fin 4) (l l' : Fin 3),
      (slitCorner b).succAbove 0 = l → (slitCorner b).succAbove 1 = l' →
      (∀ {r : ℕ} (k : Fin r), cellIndex k m = .inl (k, b)) →
      Γ.cellSide ⟨(Γ.foot a e).1, e, (Γ.foot a e).2, m⟩ l l' = Γ.half a e (slitPlace b) := by
    rintro b m _ _ rfl rfl hk
    have hz := coe_stdFace_slit (Γ.size_pos (Γ.foot a e).1) (Γ.foot a e).2 b
      (cellTriangle (Γ.foot a e).2 m) (congrArg (number _) (hk _)) (edgeMiddle 0 1)
    have hn := norm_slitOffset b (edgeMiddle 0 1)
    rw [cellSide, ← map_edgeMiddle]
    show Γ.sheet _ e _ = _
    rw [Γ.sheet_of_le _ e (j := (Γ.foot a e).2) (by
      rw [hz, add_sub_cancel_left, hn, hw]
      norm_num), hz, add_sub_cancel_left, tubeBox, hn, sub_self, zero_div, mul_zero, add_zero, ha]
    rfl
  cases u
  · exact main false 2 1 2 rfl rfl fun _ => rfl
  · exact main true 1 0 1 rfl rfl fun _ => rfl

/-- **The two ends of an uncut arc have the same slit.** -/
theorem slitSide_of_notMem {a : Γ.Arc} (ha : a ∉ Γ.cut) (u : Bool) :
    Γ.slitSide a true u = Γ.slitSide a false u := by
  rw [slitSide_eq_half, slitSide_eq_half, Γ.half_of_notMem ha, Γ.half_of_notMem ha, Γ.arc_eq a ha]

end FurtherTheorems.GraphHQFT.CutGraph

end
