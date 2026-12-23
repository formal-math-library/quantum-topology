/-
The Borel sums of a geometric series do not continue over their pole.
-/
import Canon.Lemmas.KnotResurgence.LogLaplace

/-!
# Borel sums of a geometric series

Near `0` the series `∑ (τ/p)ⁿ` has the Borel sums `1 / (1 - τ/p)`, with a pole at `p`.

* `PowerSeries.GeometricSum.hasBorelSumAlong`: the sums.
* `PowerSeries.GeometricSum.not_continues`: the sums in the directions just below `θ` do not
  continue to an open connected set that contains `p` and the directions just above `θ`.
-/

open Complex Filter MeasureTheory Set PowerSeries.LogLaplace
open scoped Topology

namespace PowerSeries.GeometricSum

variable {p : ℂ}

/-- The Borel sums of `∑ (τ/p)ⁿ`. -/
theorem hasBorelSumAlong (hp : p ≠ 0) {τ : ℂ} {θ : ℝ} (h : ‖τ‖ < ‖p‖ * Real.cos θ) :
    HasBorelSumAlong (mk fun n => p⁻¹ ^ n) τ θ (1 - p⁻¹ * τ)⁻¹ := by
  set u : ℂ := (Circle.exp θ : ℂ) with hu
  have hw : (-(u * (1 - p⁻¹ * τ))).re < 0 := by
    have h1 : (u * (p⁻¹ * τ)).re < Real.cos θ := by
      refine (re_le_norm _).trans_lt ?_
      rw [norm_mul, hu, Circle.norm_coe, one_mul, norm_mul, norm_inv]
      exact (inv_mul_lt_iff₀ (norm_pos_iff.2 hp)).2 h
    rw [neg_re, mul_sub, mul_one, sub_re, hu, re_circle]
    linarith
  have hw0 : u * (1 - p⁻¹ * τ) ≠ 0 := fun h0 => by simp [h0] at hw
  refine ⟨fun z => cexp (p⁻¹ * z), hasFPowerSeriesAt_iff_hasSum.2 (.of_forall fun z => ?_),
    fun t _ => by fun_prop, ?_⟩
  · rw [Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp (p⁻¹ * z)).congr_fun fun n => ?_
    rw [coeff_mk, mul_pow]
    ring
  · have h1 := intervalIntegral_tendsto_integral_Ioi 0
      ((integrableOn_exp_mul_complex_Ioi hw 0).const_mul u) tendsto_id
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hw 0] at h1
    convert h1 using 2
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [mul_assoc, ← Complex.exp_add, ← hu]
      ring_nf
    · have h2 := left_ne_zero_of_mul hw0
      have h3 := right_ne_zero_of_mul hw0
      rw [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
      field_simp

/-- The sums in the directions just below `θ` do not continue over the pole. -/
theorem not_continues (hp : p ≠ 0) {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hpU : p ∈ U) {θ : ℝ}
    (hθ : ∀ s φ : ℝ, 0 < s → 0 < φ → φ < 1 → (s : ℂ) * Circle.exp (θ + φ) ∈ U) (G : ℂ → ℂ) :
    ¬ (AnalyticOn ℂ G U ∧ ∃ δ > (0 : ℝ), ∀ α ∈ Ioo (θ - δ) θ, ∀ η > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ τ ∈ U, ‖τ‖ < r → η * ‖τ‖ ≤ (τ * Circle.exp (-α)).re →
        HasBorelSumAlong (mk fun n => p⁻¹ ^ n) τ (α - τ.arg) (G τ)) := by
  rintro ⟨hG, δ, hδ, h⟩
  obtain ⟨a, ha0, ha⟩ := exists_between (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))
  have hcos : 0 < Real.cos (1 / 2 + a) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_gt_three, ha.trans_le (min_le_right _ _)]⟩
  obtain ⟨η, hη0, hη⟩ := exists_between hcos
  obtain ⟨r, hr, h⟩ := h (θ - a) ⟨by linarith [ha.trans_le (min_le_left _ _)], by linarith⟩ η hη0
  have hn := norm_pos_iff.2 hp
  obtain ⟨s, hs0, hs⟩ := exists_between (lt_min hr (mul_pos hn hη0))
  have hmem := hθ s (1 / 2) hs0 (by norm_num) (by norm_num)
  set z : ℂ := (s : ℂ) * Circle.exp (θ + 1 / 2) with hz
  have hzn : ‖z‖ = s := by
    rw [hz, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hs0.le]
  have hzre : η * ‖z‖ < (z * Circle.exp (-(θ - a))).re := by
    rw [hzn, hz, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, re_ofReal_mul, re_circle,
      show θ + 1 / 2 + -(θ - a) = 1 / 2 + a by ring, mul_comm]
    exact mul_lt_mul_of_pos_left hη hs0
  have hev : ∀ᶠ τ in 𝓝 z, G τ * (1 - p⁻¹ * τ) = 1 := by
    filter_upwards [hU.mem_nhds hmem,
      continuous_norm.continuousAt.eventually_lt continuousAt_const (hzn.trans_lt hs),
      (by fun_prop : ContinuousAt (fun τ : ℂ => η * ‖τ‖) z).eventually_lt
        (by fun_prop : ContinuousAt (fun τ : ℂ => (τ * Circle.exp (-(θ - a))).re) z) hzre,
      eventually_ne_nhds (norm_ne_zero_iff.1 (hzn ▸ hs0.ne'))] with τ h1 h2 h3 h4
    have h5 : η ≤ Real.cos (θ - a - τ.arg) := by
      rw [re_mul_circle_neg, mul_comm] at h3
      exact (lt_of_mul_lt_mul_left h3 (norm_nonneg τ)).le
    have h6 : ‖τ‖ < ‖p‖ * η := h2.trans_le (min_le_right _ _)
    rw [sum_unique (h τ h1 (h2.trans_le (min_le_left _ _)) h3.le)
      (hasBorelSumAlong hp (h6.trans_le (mul_le_mul_of_nonneg_left h5 hn.le)))]
    refine inv_mul_cancel₀ fun h0 => ?_
    have h7 : τ = p := by
      field_simp at h0
      linear_combination -h0
    rw [h7] at h6
    exact h6.not_ge (mul_le_of_le_one_right hn.le (h5.trans (Real.cos_le_one _)))
  have hQ : AnalyticOnNhd ℂ (fun τ => 1 - p⁻¹ * τ) U := fun τ _ => by fun_prop
  have key := ((hU.analyticOn_iff_analyticOnNhd.1 hG).mul hQ).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (1 : ℂ))) hc hmem hev hpU
  simp [hp] at key

end PowerSeries.GeometricSum
