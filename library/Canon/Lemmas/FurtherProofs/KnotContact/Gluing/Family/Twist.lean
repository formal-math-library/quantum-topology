/-
The complex structures of the half plane after small motions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion

/-!
# Slopes as functions of the partial derivatives

The slope of a motion is a smooth function of the partial derivatives of the motion, with bounds for
small motions that do not depend on anything.

## Main results

* `KnotContact.Gluing.hasFDerivAt_slopeOf`: the derivative at the identity.
* `KnotContact.Gluing.exists_isTwist`: the bounds.
-/

open Set Metric
open scoped ContDiff

namespace KnotContact.Gluing

theorem slopeOf_zero : slopeOf 0 = Complex.I := by
  simp [slopeOf]

theorem contDiffOn_slopeOf : ContDiffOn ℝ ∞ slopeOf (ball 0 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => 1 + p.1) (ball 0 1) := by fun_prop
  have h2 : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => Complex.I + p.2) (ball 0 1) := by fun_prop
  refine (h1.mul (h2.inv fun p hp h => ?_)).neg
  have h3 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, Complex.norm_I] at h3
  exact lt_irrefl 1 h3

/-- The derivative of the slope at the identity. -/
theorem hasFDerivAt_slopeOf : HasFDerivAt slopeOf
    (Complex.I • ContinuousLinearMap.fst ℝ ℂ ℂ - ContinuousLinearMap.snd ℝ ℂ ℂ) 0 := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => Complex.I + p.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) 0 :=
    hasFDerivAt_snd.const_add _
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => 1 + p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) 0 :=
    hasFDerivAt_fst.const_add _
  have h3 := (h2.mul ((hasFDerivAt_inv' (by simp)).comp 0 h1)).neg
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
  simp only [neg_apply, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_zero, Prod.snd_zero,
    Function.comp_apply, ContinuousLinearMap.mulLeftRight_apply, add_zero, one_smul, smul_eq_mul,
    Complex.inv_I]
  linear_combination p.2 * Complex.I_mul_I

/-- **The slopes of small motions** are complex structures of the domain with fixed bounds. -/
theorem exists_isTwist : ∃ C : ℝ, ∀ X : Finset ℂ,
    IsTwist X C fun _ (p : ℂ × ℂ) => slopeOf ((1 / 2 : ℝ) • p) := by
  set f : ℂ × ℂ → ℂ := fun p => slopeOf ((1 / 2 : ℝ) • p) with hf
  have hs : ContDiffOn ℝ ∞ f (ball 0 2) := by
    refine contDiffOn_slopeOf.comp (by fun_prop) fun p hp => ?_
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (ball 0 2) := hs.fderiv_of_isOpen isOpen_ball (by simp)
  have hK : IsCompact (closedBall (0 : ℂ × ℂ) 1) := isCompact_closedBall _ _
  have hsub : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  obtain ⟨C₁, h1⟩ := hK.exists_bound_of_continuousOn (hs.continuousOn.mono hsub)
  obtain ⟨C₂, h2⟩ := hK.exists_bound_of_continuousOn (hd.continuousOn.mono hsub)
  obtain ⟨C₃, h3⟩ := hK.exists_bound_of_continuousOn
    ((hd.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)).continuousOn.mono hsub)
  refine ⟨max C₁ (max C₂ C₃), fun X => ⟨?_, fun z _ q hq => ?_, fun z _ q hq => ?_,
    fun z _ q hq => ?_⟩⟩
  · exact hs.comp (f := fun a : ℂ × ℂ × ℂ => a.2) (by fun_prop) fun a ha =>
      hsub (ball_subset_closedBall ha.2)
  · exact (h1 q (ball_subset_closedBall hq)).trans (le_max_left _ _)
  · exact (h2 q (ball_subset_closedBall hq)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h3 q (ball_subset_closedBall hq)).trans ((le_max_right _ _).trans (le_max_right _ _))

end KnotContact.Gluing
