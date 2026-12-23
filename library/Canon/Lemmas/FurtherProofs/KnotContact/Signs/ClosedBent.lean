/-
The sign of a problem on the closed disc in the coordinate `x₀ - 1 / z`.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedAffine
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ProblemLists

/-!
# Closed problems turned about a boundary point

The map `z ↦ x₀ - 1 / z` carries the closed disc to itself and infinity to the point `x₀` of the
boundary.  So the sign of a problem does not change in this coordinate.

## Main results

* `KnotContact.EndProblem.HasClosedSign.bent`: the sign.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **The sign of a problem on the closed disc in the coordinate `x₀ - 1 / z`.**  Its equations do
not read the value at the origin, and the images of its unknowns vanish far out. -/
theorem EndProblem.HasClosedSign.bent {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    {B B' : ℂ → Vec →L[ℝ] Vec} {l : List (ℂ → Vec)} {L : List ((ℂ → Vec) → ℝ)} {σ : ℤˣ}
    (h : (ofLists F' B' l L).HasClosedSign σ) {x₀ : ℝ} (hF : ContDiff ℝ ∞ F)
    (hB : ContDiffOn ℝ ∞ B upperHalf) (hF' : ContDiff ℝ ∞ F') (hB' : ContDiffOn ℝ ∞ B' upperHalf)
    (hFF' : ∀ s : ℝ, s ≠ 0 → F' s = F (x₀ - s⁻¹))
    (hBB' : ∀ z ∈ upperHalf, z ≠ 0 → B' z = ((starRingEnd ℂ) z ^ 2)⁻¹ • B (x₀ - z⁻¹))
    (hL : ∀ q ∈ L, q ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    (hl : ∀ φ ∈ l, φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → φ z = 0) :
    (ofLists F B (l.map fun φ z => invertForm φ (z - x₀))
      (L.map fun q ξ => q fun z => ξ (x₀ + invert z))).HasClosedSign σ := by
  have hadd : MapsTo (fun z : ℂ => x₀ + z) upperHalf upperHalf := fun z hz => by
    simpa [upperHalf] using hz
  have h1 := h.turned hF'.continuous.continuousAt hB' (fun i => hL _ (L.get_mem i))
    (F := fun s => F (x₀ + s))
    (hF.continuous.comp (continuous_const.add continuous_id)).continuousAt
    (fun s hs => ?_) (B := fun z => B (x₀ + z))
    (hB.comp (contDiff_const.add contDiff_id).contDiffOn hadd) (fun z hz hz0 => ?_)
    (ψ := fun j => invertForm (l.get j)) (fun j z hz => ?_) (fun j z hz => ?_) fun j z _ _ => rfl
  · have h2 := h1.affine one_pos (-x₀)
    have h3 {α β : Type} (f : α → β) (l : List α) : l.map f = List.ofFn fun i => f (l.get i) := by
      conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
      rfl
    rw [h3, h3, ofLists_ofFn]
    refine (congrArg (EndProblem.HasClosedSign · σ) ?_).mp h2
    simp only [EndProblem.affine, EndProblem.turned, ofLists]
    congr 1
    · simp
    · simp
    · simp [sub_eq_add_neg]
    · simp [add_comm]
  · change F _ = F' _
    rw [hFF' _ (div_ne_zero (by norm_num) hs), inv_div, div_neg, div_one, sub_neg_eq_add]
  · have h2 (w : ℂ) : (x₀ : ℂ) - w⁻¹ = x₀ + invert w := by
      rw [invert, neg_div, one_div, sub_eq_add_neg]
    change B _ = invertForm B' z
    rw [invertForm, hBB' _ (invert_mem_upperHalf hz) (invert_ne_zero hz0), h2]
    exact (invertForm_invertForm (fun w => B (x₀ + w)) hz0).symm
  · obtain ⟨hj, R, hR⟩ := hl _ (l.get_mem j)
    rcases eq_or_ne z 0 with rfl | hz0
    · refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_
        (by simp [invertForm])
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ)
        (inv_pos.2 (zero_lt_one.trans_le (le_max_right R 1))))] with w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [invertForm]
      rw [mem_ball_zero_iff, lt_inv_comm₀ (norm_pos_iff.2 hw0) (by positivity)] at hw
      rw [invertForm, hR _ (norm_invert w ▸ (le_max_left R 1).trans hw.le), smul_zero]
    · exact contDiffWithinAt_invertForm (puncturedHalf_elim0 ▸ hj.2.1) hz hz0
  · rcases eq_or_ne z 0 with rfl | hz0
    · simp [upperHalf] at hz
    rw [invertForm, (hl _ (l.get_mem j)).1.1 _ fun h2 => hz ?_, smul_zero]
    rw [← invert_invert hz0]
    exact invert_mem_upperHalf (puncturedHalf_elim0 ▸ h2)

end KnotContact

end
