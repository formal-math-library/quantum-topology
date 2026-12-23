/-
Borel sums continued to the two half-planes: examples.
-/
import Canon.KnotResurgence.Stokes
import Canon.Lemmas.KnotResurgence.LogLaplace

/-!
# Continued sums of linear series and of the series with one branch point

* `1`, `X` and the series with Borel transform `log (1 + ζ)` continue their sums to horodiscs;
* small example families for connection formulas with powers of the variable.
-/

noncomputable section

open Complex Filter MeasureTheory Set

open scoped Real Topology

namespace Resurgence.HalfPlaneSums

open PowerSeries PowerSeries.LogLaplace

/-- The series `X` has the sum `τ` where the Laplace integral converges. -/
theorem sum_X (τ : ℂ) {θ : ℝ} (hθ : 0 < Real.cos θ) :
    HasBorelSumAlong (PowerSeries.X : PowerSeries ℂ) τ θ τ := by
  refine ⟨id, hasFPowerSeriesAt_iff_hasSum.mpr (Eventually.of_forall fun z => ?_),
    fun _ _ => analyticAt_id, ?_⟩
  · have h := hasSum_single
      (f := fun n => coeff n (PowerSeries.X : PowerSeries ℂ) / (n.factorial : ℂ) * z ^ n) 1
      fun n hn => by simp [coeff_X, hn]
    simpa using h
  · set u : ℂ := (Circle.exp θ : ℂ) with hu
    let F : ℝ → ℂ := fun t => -(cexp (-(t * u)) * (τ + τ * (t * u)))
    have hF : ∀ t : ℝ, HasDerivAt F (u * cexp (-(t * u)) * (t * u * τ)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
      refine ((h1.neg.cexp).mul ((h1.const_mul τ).const_add τ)).neg.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    simp only [id, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    suffices h : Tendsto F atTop (𝓝 0) by simpa [F] using h.sub_const (F 0)
    refine squeeze_zero_norm' (a := fun t => ‖τ‖ * Real.exp (-(Real.cos θ * t)) +
      ‖τ‖ * (t ^ (1 : ℝ) * Real.exp (-(Real.cos θ) * t))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hre : (-((t : ℂ) * u)).re = -(Real.cos θ * t) := by
        rw [neg_re, re_ofReal_mul, hu, re_circle, mul_comm]
      simp only [F, norm_neg, norm_mul, norm_exp, hre, Real.rpow_one, neg_mul]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans (le_of_eq ?_)
      simp only [norm_mul, norm_real, hu, Circle.norm_coe, Real.norm_eq_abs, abs_of_nonneg ht]
      ring
    · have h1 : Tendsto (fun t : ℝ => Real.exp (-(Real.cos θ * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hθ)
      simpa using (h1.const_mul ‖τ‖).add
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hθ).const_mul ‖τ‖)

/-- The series `1` continues its sums to the constant function `1` on a set avoiding `0`. -/
theorem continuesSumsBelow_one {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) (θ : ℝ) :
    (1 : PowerSeries ℂ).ContinuesSumsBelow θ U fun _ => 1 :=
  ⟨analyticOn_const, 1, one_pos, fun _ _ _ hη => ⟨1, one_pos, fun τ hτ _ h =>
    sum_one τ (cos_pos_of_le (fun h' => h0 (h' ▸ hτ)) hη h)⟩⟩

/-- The series `X` continues its sums to the identity on a set avoiding `0`. -/
theorem continuesSumsBelow_X {U : Set ℂ} (h0 : (0 : ℂ) ∉ U) (θ : ℝ) :
    (PowerSeries.X : PowerSeries ℂ).ContinuesSumsBelow θ U fun τ => τ :=
  ⟨analyticOn_id, 1, one_pos, fun _ _ _ hη => ⟨1, one_pos, fun τ hτ _ h =>
    sum_X τ (cos_pos_of_le (fun h' => h0 (h' ▸ hτ)) hη h)⟩⟩

/-- Neither horodisc of positive `R` contains `0`. -/
theorem zero_notMem_horodisc {R : ℝ} (hR : 0 < R) :
    (0 : ℂ) ∉ {τ : ℂ | R < (-1 / τ).im} ∧ (0 : ℂ) ∉ {τ : ℂ | (-1 / τ).im < -R} :=
  ⟨by simp [hR.le], by simp [hR.le]⟩

/-- Across the lower half-plane the continued sums of the logarithm are `L` below `2π` and
`L + 2πi exp (1/τ)` below `π`. -/
theorem continuesSumsBelow_logSeries :
    logSeries.ContinuesSumsBelow (π + π) {τ : ℂ | (-1 / τ).im < -1} (fun τ => laplace 1 τ) ∧
      logSeries.ContinuesSumsBelow π {τ : ℂ | (-1 / τ).im < -1}
        (fun τ => laplace 1 τ + 2 * π * I * cexp (1 / τ)) := by
  have him : ∀ τ ∈ {τ : ℂ | (-1 / τ).im < -1}, τ.im < 0 := fun τ h => im_neg_of_lower one_pos h
  have hne : ∀ τ ∈ {τ : ℂ | (-1 / τ).im < -1}, τ ≠ 0 := fun τ h h0 => by
    simpa [h0] using him τ h
  have hV : AnalyticOn ℂ (fun τ => laplace 1 τ) {τ : ℂ | (-1 / τ).im < -1} :=
    analyticOn_laplace_one.mono fun τ h => mem_slitPlane_iff.mpr (.inr (him τ h).ne)
  refine ⟨⟨hV, π / 2, by positivity, fun α hα η hη => ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩,
    ⟨hV.add (AnalyticOnNhd.analyticOn fun τ hτ =>
      analyticAt_const.mul ((analyticAt_const.div analyticAt_id (hne τ hτ)).cexp)),
      π / 2, by positivity, fun α hα η hη => ⟨1, one_pos, fun τ hτ _ h => ?_⟩⟩⟩
  · have hsin : Real.sin α < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2])
        (by linarith [hα.1, Real.pi_pos])
    refine hasBorelSumAlong_same_side (d := I) (fun z => mem_slitPlane_of_re_mul_I_pos)
      (by simpa using him τ hτ) (cos_pos_of_le (hne τ hτ) hη h) ?_
    rw [mul_I_re, im_dir, neg_pos]
    exact mul_neg_of_pos_of_neg (norm_pos_iff.mpr (hne τ hτ)) hsin
  · have hsin : 0 < Real.sin α :=
      Real.sin_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have hcos : Real.cos α < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    have hre : τ.re < 0 := by
      have h0 := lt_of_lt_of_le (mul_pos hη (norm_pos_iff.mpr (hne τ hτ))) h
      rw [re_mul_circle_neg'] at h0
      nlinarith [him τ hτ]
    refine hasBorelSumAlong_crossed hre (him τ hτ) (cos_pos_of_le (hne τ hτ) hη h) ?_
    rw [im_dir]
    exact mul_pos (norm_pos_iff.mpr (hne τ hτ)) hsin

/-- The same for `-τ`: across the upper half-plane. -/
theorem continuesSumsBelow_logSeries_neg :
    (rescale (-1) logSeries).ContinuesSumsBelow (0 + π) {τ : ℂ | 1 < (-1 / τ).im}
        (fun τ => laplace 1 (-τ)) ∧
      (rescale (-1) logSeries).ContinuesSumsBelow 0 {τ : ℂ | 1 < (-1 / τ).im}
        (fun τ => laplace 1 (-τ) + 2 * π * I * cexp (1 / -τ)) := by
  have key : ∀ {θ : ℝ} {G : ℂ → ℂ},
      logSeries.ContinuesSumsBelow (θ + π) {τ : ℂ | (-1 / τ).im < -1} G →
        (rescale (-1) logSeries).ContinuesSumsBelow θ {τ : ℂ | 1 < (-1 / τ).im}
          fun τ => G (-τ) := by
    rintro θ G ⟨hG, δ, hδ, h⟩
    have hs : (Circle.exp π : ℂ) = -1 := by simp [Circle.coe_exp]
    have hmem : ∀ τ ∈ {τ : ℂ | 1 < (-1 / τ).im}, -τ ∈ {τ : ℂ | (-1 / τ).im < -1} :=
      fun τ hτ => by simpa [neg_div] using hτ
    refine ⟨hG.comp analyticOn_id.neg hmem, δ, hδ, fun α hα η hη => ?_⟩
    obtain ⟨r, hr, hr'⟩ := h (α + π) ⟨by linarith [hα.1], by linarith [hα.2]⟩ η hη
    refine ⟨r, hr, fun τ hτ hn hre => sum_rescale_neg (circle_half_turn
      (fun h => (zero_notMem_horodisc one_pos).1 (by simpa [h] using hτ)) hs α)
      (hr' (-τ) (hmem τ hτ) (by rwa [norm_neg]) ?_)⟩
    rwa [norm_neg, re_half_turn τ hs]
  refine ⟨key ?_, key (θ := 0) (G := fun τ => laplace 1 τ + 2 * π * I * cexp (1 / τ))
    ((zero_add π).symm ▸ continuesSumsBelow_logSeries.2)⟩
  rw [zero_add]
  exact continuesSumsBelow_logSeries.1

/-- Two copies of the series `1`. -/
def twin : ExponentialFamily (Fin 2) where
  action _ := 0
  series _ := 1

/-- The series with Borel transform `log (1 + ζ)` and the series `X`, with prefactors
`exp (-1/τ)` and `1`. -/
def branchX : ExponentialFamily (Fin 2) where
  action := ![-(2 * π * I), 0]
  series := ![logSeries, PowerSeries.X]

/-- The same in `-τ`, the branch point at `1`. -/
def mirrorX : ExponentialFamily (Fin 2) where
  action := ![2 * π * I, 0]
  series := ![rescale (-1) logSeries, PowerSeries.X]

/-- The identity plus `-2πi` in the place `(0, 1)`. -/
def branchMatrix (a b : Fin 2) (n : ℤ) : ℂ :=
  (if a = b ∧ n = 0 then 1 else 0) + if a = 0 ∧ b = 1 ∧ n = 0 then -(2 * π * I) else 0

/-- The singular point of `branchX` from the first series to the second is `-1`, that of `mirrorX`
is `1`. -/
theorem singularPoint_branchX :
    branchX.singularPoint 0 1 0 = -1 ∧ mirrorX.singularPoint 0 1 0 = 1 := by
  simp [branchX, mirrorX, ExponentialFamily.singularPoint]

end Resurgence.HalfPlaneSums

end
