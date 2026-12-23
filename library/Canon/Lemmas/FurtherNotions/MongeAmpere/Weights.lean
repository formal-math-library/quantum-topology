/-
Cut-offs of the absolute value whose second derivative is bounded by that of a convex function.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cut-offs of the absolute value

## Main result

* `FurtherNotions.MongeAmpere.exists_weights`: a smooth function that is `|t|` for small negative `t`
  and vanishes for large ones, and a convex function whose second derivative bounds that of the
  first.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.MongeAmpere

/-- A continuous function has a smooth primitive when it is smooth. -/
theorem contDiff_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ s in a..t, f s) ∧ deriv (fun t => ∫ s in a..t, f s) = f := by
  have h : ∀ t, HasDerivAt (fun t => ∫ s in a..t, f s) (f t) t := fun t =>
    hf.continuous.integral_hasStrictDerivAt a t |>.hasDerivAt
  have e : deriv (fun t => ∫ s in a..t, f s) = f := funext fun t => (h t).deriv
  exact ⟨contDiff_infty_iff_deriv.2 ⟨fun t => (h t).differentiableAt, by rwa [e]⟩, e⟩

/-- **A cut-off of the absolute value** on the negative numbers, and a convex function whose second
derivative bounds that of the cut-off. -/
theorem exists_weights : ∃ (g h : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ h ∧ 0 ≤ C ∧
    (∀ t ≤ -3, g t = 0 ∧ h t = 0) ∧ ∀ t ≤ 0, 0 ≤ g t ∧ g t ≤ -t ∧ (-1 ≤ t → -t ≤ g t) ∧
      |deriv g t| ≤ C ∧ |deriv h t| ≤ C ∧ |deriv (deriv g) t| ≤ deriv (deriv h) t := by
  let θ := Real.smoothTransition
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff
  let g (t : ℝ) : ℝ := -t * θ (t + 2)
  have hg : ContDiff ℝ ∞ g := contDiff_neg.mul (hθ.comp (contDiff_id.add contDiff_const))
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hg'' : ContDiff ℝ ∞ (deriv (deriv g)) := (contDiff_infty_iff_deriv.1 hg').2
  have h0 : ∀ t < -2, g =ᶠ[𝓝 t] fun _ => 0 := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    have h1 : θ (s + 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hs])
    simp only [g, h1, mul_zero]
  have h0' : ∀ t < -2, deriv g =ᶠ[𝓝 t] fun _ => 0 := fun t ht => by
    simpa using (h0 t ht).deriv
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hg'.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hg''.continuous.continuousOn
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 (by norm_num))
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 (by norm_num))
  let q (t : ℝ) : ℝ := C₂ * θ (t + 3)
  have hq : ContDiff ℝ ∞ q := contDiff_const.mul (hθ.comp (contDiff_id.add contDiff_const))
  have hq0 : ∀ t ≤ -3, q t = 0 := fun t ht => by
    have h1 : θ (t + 3) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [q, h1, mul_zero]
  have hqn : ∀ t, 0 ≤ q t := fun t => mul_nonneg hC₂0 (Real.smoothTransition.nonneg _)
  have hqC : ∀ t, q t ≤ C₂ := fun t => mul_le_of_le_one_right hC₂0 (Real.smoothTransition.le_one _)
  obtain ⟨hp, hp'⟩ := contDiff_integral hq (-3)
  obtain ⟨hh, hh'⟩ := contDiff_integral hp (-3)
  have hp0 : ∀ t ≤ -3, ∫ s in (-3)..t, q s = 0 := fun t ht =>
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => hq0 s (by
      rw [uIoc_of_ge ht] at hs
      exact hs.2))
  refine ⟨g, fun t => ∫ r in (-3)..t, ∫ s in (-3)..r, q s, C₁ + 3 * C₂, hg, hh, by positivity,
    fun t ht => ⟨(h0 t (by linarith)).self_of_nhds, ?_⟩, fun t ht => ⟨?_, ?_, fun ht1 => ?_, ?_, ?_,
      ?_⟩⟩
  · exact intervalIntegral.integral_zero_ae (Eventually.of_forall fun s hs => hp0 s (by
      rw [uIoc_of_ge ht] at hs
      exact hs.2))
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)
  · have h1 : θ (t + 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [g, h1, mul_one, le_refl]
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    by_cases h2 : t < -2
    · rw [(h0' t h2).self_of_nhds, abs_zero]
      exact hC₁0
    · exact hC₁ t ⟨not_lt.1 h2, ht⟩
  · rw [hh']
    refine le_add_of_nonneg_of_le hC₁0 ?_
    beta_reduce
    rcases le_total t (-3) with h2 | h2
    · rw [hp0 t h2, abs_zero]
      positivity
    · have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -3) (b := t) (f := q)
        (C := C₂) fun s _ => by
          rw [Real.norm_of_nonneg (hqn s)]
          exact hqC s
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t - -3)] at h3
      nlinarith
  · rw [hh', hp']
    by_cases h2 : t < -2
    · rw [(h0' t h2).deriv_eq, deriv_const, abs_zero]
      exact hqn t
    · have h1 : θ (t + 3) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simpa only [q, h1, mul_one, Real.norm_eq_abs] using hC₂ t ⟨not_lt.1 h2, ht⟩

end FurtherNotions.MongeAmpere

end
