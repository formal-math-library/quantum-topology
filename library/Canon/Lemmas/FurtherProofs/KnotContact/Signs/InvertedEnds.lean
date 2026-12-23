/-
Smooth functions of the half plane turned about, near infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndChange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSections

/-!
# Functions that extend to the point at infinity

The map `z ↦ -1 / z` turns the half plane about, so a smooth function of `-1 / z` extends to the
point at infinity.  In logarithmic coordinates it has bounded derivatives near infinity, and it
tends exponentially to its value there.

## Main results

* `KnotContact.isEndBounded_comp_invert`: its derivatives are bounded.
* `KnotContact.isExpDecaying_comp_invert`: it tends exponentially to its value at the point.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}

theorem invert_exp (w : ℂ) : invert (Complex.exp w) = -Complex.exp (-(1 : ℝ) * w) := by
  simp [invert, Complex.exp_neg, neg_div]

/-- A function that is smooth at the origin is bounded with all derivatives at infinity, in the
inverted coordinate. -/
theorem isEndBounded_comp_invert (hf : ContDiffOn ℝ ∞ f upperHalf) :
    IsEndBounded 1 fun w => f (invert (Complex.exp w)) := by
  have he : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (-(1 : ℝ) * w) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  obtain ⟨R, hR⟩ := ((isExpDecaying_cexp (.inl rfl)).isEndBounded (.inl rfl) (R := 0)
    he.contDiffOn).clm_comp (-.id ℝ ℂ)
  have hs := uniqueDiffOn_stripTail 1 (max R 0)
  have h1 : UniqueDiffOn ℝ (upperHalf ∩ ball (0 : ℂ) 1) :=
    uniqueDiffOn_upperHalf.inter isOpen_ball
  have h2 : FloerAnalysis.HasUniformDerivBounds ⊤ (fun _ : Unit => f) (upperHalf ∩ ball 0 1) :=
    .of_contDiffOn_isCompact hf uniqueDiffOn_upperHalf
      ((isCompact_closedBall (0 : ℂ) 1).inter_left ScaledHalfPlane.isClosed_upperHalf)
      inter_subset_left (inter_subset_inter_right _ ball_subset_closedBall) h1
  refine ⟨max R 0, (h2.comp (hR.mono (stripTail_subset (le_max_left _ _)) hs
    (uniqueDiffOn_stripTail _ _)) h1 hs fun _ w hw => ?_).congr fun _ w _ =>
      congrArg f (invert_exp w)⟩
  have h3 : 0 < 1 * w.re := (le_max_right R 0).trans_lt hw.2
  have h4 : invert (Complex.exp w) ∈ upperHalf ∩ ball (0 : ℂ) 1 := by
    refine ⟨invert_mem_upperHalf (mapsTo_exp_upperHalf hw.1), ?_⟩
    rw [mem_ball_zero_iff, norm_invert, Complex.norm_exp, ← Real.exp_neg, Real.exp_lt_one_iff]
    linarith
  rwa [invert_exp] at h4

/-- It tends exponentially to its value at the origin. -/
theorem isExpDecaying_comp_invert (hf : ContDiffOn ℝ ∞ f upperHalf) :
    IsExpDecaying 1 fun w => f (invert (Complex.exp w)) - f 0 := by
  have h0 : (0 : ℂ) ∈ upperHalf ∩ closedBall 0 1 := ⟨by simp [upperHalf], by simp⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ) 1).inter_left
    ScaledHalfPlane.isClosed_upperHalf).exists_bound_of_continuousOn
    ((hf.continuousOn_fderivWithin uniqueDiffOn_upperHalf (by simp)).mono inter_subset_left)
  refine (((isEndBounded_comp_invert hf).add (isEndBounded_const 1 (-f 0))).isExpDecaying
    (.inl rfl) one_pos (M := C) (N := 0) fun w hw h => ?_).congr (R := 0) fun w _ _ =>
      sub_eq_add_neg _ _
  have h1 : ‖invert (Complex.exp w)‖ = Real.exp (-1 * (1 * w.re)) := by
    rw [norm_invert, Complex.norm_exp, ← Real.exp_neg, one_mul, neg_one_mul]
  have h2 := (ScaledHalfPlane.convex_upperHalf.inter (convex_closedBall (0 : ℂ)
    1)).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f) (fun z hz =>
      ((hf.differentiableOn (by simp) z hz.1).hasFDerivWithinAt.mono inter_subset_left)) hC h0
    (y := invert (Complex.exp w)) ⟨invert_mem_upperHalf (mapsTo_exp_upperHalf hw), by
      rw [mem_closedBall_zero_iff, h1, Real.exp_le_one_iff]
      linarith⟩
  rwa [sub_zero, h1, sub_eq_add_neg] at h2

end KnotContact
