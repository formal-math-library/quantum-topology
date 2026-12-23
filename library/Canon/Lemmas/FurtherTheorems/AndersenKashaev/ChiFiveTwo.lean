import Canon.Lemmas.QuantisationTheory.FiveTwoIntegral.Limit
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.WaveFunction

/-!
# The integrals `χ(x)` of the knot `5₂`

The integral that defines the function `χ(x)` of Andersen and Kashaev for the knot `5₂` is one of
the line integrals that the partition functions of the knot are made of.  For small `b` it does not
vanish at `x = 0`; on the lines above the real axis it diverges.  This file does not use the
definition of the function.

## Main results

* `FurtherTheorems.AndersenKashaev.integral_fiveTwo_line`: the integral as a line integral.
* `FurtherTheorems.AndersenKashaev.exists_value_one_three_ne_zero`: a value that is not zero.
* `FurtherTheorems.AndersenKashaev.integral_fiveTwo_above`: divergence above the real axis.
-/

noncomputable section

open Complex MeasureTheory Filter QuantisationTheory.FiveTwo StateIntegral
open scoped Real Topology ComplexConjugate

namespace FurtherTheorems.AndersenKashaev

/-- On every line the integral is one of those that the partition functions of `5₂` are made of. -/
theorem integral_fiveTwo_line {b : ℂ} (hb : IsParameter b) (ε x : ℝ) :
    ∫ t : ℝ, exp (π * I * (t - ε * I - x) * (t - ε * I + x)) / (faddeevPhiC b (t - ε * I + x) *
        faddeevPhiC b (t - ε * I - x) * faddeevPhiC b (t - ε * I)) =
      exp (-(π * I * x ^ 2)) * lineIntegral b (-(ε / halfWidth b)) x 0 0 0 := by
  rw [lineIntegral, ← integral_const_mul]
  congr 1
  funext t
  have e : (t : ℂ) + halfWidth b * (-(ε / halfWidth b) : ℝ) * I = t - ε * I := by
    have h : (halfWidth b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.halfWidth_pos.ne'
    push_cast
    field_simp
    ring
  simp only [e, lineKernel]
  rw [mul_div_assoc', ← exp_add]
  congr 2
  · push_cast
    ring
  · congr 2 <;> push_cast <;> ring

/-- At `x = 0` the integral is the conjugate of the state integral `I_{1,3}`. -/
theorem integral_fiveTwo_zero {b : ℝ} (hb : 0 < b) :
    ∫ t : ℝ, exp (π * I * (t - (phiHalfWidth b / 2 : ℝ) * I - (0 : ℝ)) *
        (t - (phiHalfWidth b / 2 : ℝ) * I + (0 : ℝ))) /
      (faddeevPhiC b (t - (phiHalfWidth b / 2 : ℝ) * I + (0 : ℝ)) *
        faddeevPhiC b (t - (phiHalfWidth b / 2 : ℝ) * I - (0 : ℝ)) *
        faddeevPhiC b (t - (phiHalfWidth b / 2 : ℝ) * I)) =
      conj (value 1 3 b (phiHalfWidth b / 2)) := by
  have h := waveProfile_zero hb
  have hh := (phiHalfWidth_pos hb).ne'
  rw [waveProfile, mul_assoc] at h
  rw [integral_fiveTwo_line (isParameter_ofReal hb), halfWidth_ofReal,
    show phiHalfWidth b / 2 / phiHalfWidth b = 1 / 2 by field_simp]
  exact mul_left_cancel₀ (exp_ne_zero _) h

/-- The exponent of the state integral `I_{1,3}` has a critical point over a height in `(0, π)`:
three times the logarithm of the root of `X³ = X - 1` in the upper half plane. -/
theorem exists_slope_eq_zero :
    ∃ h r₀ : ℝ, 0 < h ∧ h < π ∧ QuantisationTheory.FiveTwo.slope (onLine h r₀) = 0 := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ :
      (0 : ℝ) ∈ (fun r : ℝ => r ^ 3 - r + 1) '' Set.Icc (-(4 / 3)) (-(5 / 4)) :=
    intermediate_value_Icc (by norm_num) (by fun_prop) (by constructor <;> norm_num)
  simp only at hr
  have hs0 : 0 < 3 * r ^ 2 / 4 - 1 := by nlinarith
  set s := √(3 * r ^ 2 / 4 - 1) with hs
  have hs1 : 0 < s := Real.sqrt_pos.2 hs0
  have hs2 : s ^ 2 = 3 * r ^ 2 / 4 - 1 := Real.sq_sqrt hs0.le
  set X : ℂ := ⟨-r / 2, s⟩ with hX
  have hX3 : X ^ 3 = X - 1 := by
    apply Complex.ext <;> simp [pow_succ, hX]
    · linear_combination hr + (3 * r / 2) * hs2
    · linear_combination (-s) * hs2
  have hX0 : X ≠ 0 := fun h => hs1.ne' (congrArg im h)
  have h0 : 0 < X.arg := by
    refine lt_of_le_of_ne (arg_nonneg_iff.2 hs1.le) fun h => hs1.ne' (arg_eq_zero_iff.1 h.symm).2
  have h1 : X.arg < π / 3 := by
    by_contra! hle
    have h2 := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨h0.le, arg_le_pi X⟩ hle
    rw [Real.cos_pi_div_three, cos_arg hX0, div_le_iff₀ (norm_pos_iff.2 hX0)] at h2
    have h3 : ‖X‖ ^ 2 = (-r / 2) ^ 2 + s ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      ring
    have h4 : X.re = -r / 2 := rfl
    rw [h4] at h2
    nlinarith [norm_nonneg X]
  refine ⟨3 * X.arg, 3 * (log X).re, by positivity, by linarith, ?_⟩
  have hu : onLine (3 * X.arg) (3 * (log X).re) = 3 * log X := by
    apply Complex.ext <;> simp [log_im]
  rw [hu, QuantisationTheory.FiveTwo.slope, show (3 : ℂ) * log X = (3 : ℕ) * log X by norm_num,
    exp_nat_mul, exp_log hX0, hX3]
  norm_num

/-- For a small `b` the state integral `I_{1,3}(b)` is not zero. -/
theorem exists_value_one_three_ne_zero :
    ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε < (b + b⁻¹) / 2 → value 1 3 b ε ≠ 0 := by
  obtain ⟨h, r₀, h0, h1, hc⟩ := exists_slope_eq_zero
  have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < phiHalfWidth b / 2 ∧ phiHalfWidth b / 2 < (b + b⁻¹) / 2 := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := phiHalfWidth_pos hb
    exact ⟨half_pos this, half_lt_self this⟩
  obtain ⟨b, hb, ⟨hb0, hb1⟩, hb2⟩ :=
    ((tendsto_log_norm_value h0 h1 hc hev).1.and (hev.and self_mem_nhdsWithin)).exists
  exact ⟨b, hb2, fun ε h2 h3 => by
    rwa [value_eq_value one_pos (by norm_num) hb2 h2 h3 hb0 hb1]⟩

/-- On the lines above the real axis the integral diverges at `x = 0`. -/
theorem integral_fiveTwo_above {b : ℂ} (hb : IsParameter b) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < halfWidth b) :
    ∫ t : ℝ, exp (π * I * (t + ε * I) ^ 2) / faddeevPhiC b (t + ε * I) ^ 3 = 0 := by
  refine integral_undef fun hi => ?_
  obtain ⟨K, hK0, hK⟩ := hb.exists_bound_faddeevPhiC h1
  have hc : Integrable fun _ : ℝ => (K ^ 3)⁻¹ := by
    refine hi.norm.mono' aestronglyMeasurable_const (.of_forall fun t => ?_)
    have h2 := (hK (t + ε * I) (by simp [abs_of_pos h0])).1
    have h3 := hb.faddeevPhiC_ne_zero (z := t + ε * I) (by simpa [abs_of_pos h0] using h1)
    have h4 : ‖exp (π * I * (t + ε * I) ^ 2)‖ = Real.exp (-(2 * π * t * ε)) := by
      rw [norm_exp]
      congr 1
      simp [pow_two, mul_re, mul_im]
      ring
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h2
    rw [norm_div, norm_pow, h4, Real.norm_of_nonneg (by positivity), le_div_iff₀
      (pow_pos (norm_pos_iff.2 h3) 3), inv_mul_le_iff₀ (by positivity)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 3).trans ?_
    rw [mul_pow, ← Real.exp_nat_mul]
    gcongr
    have h5 := le_max_left t 0
    have h6 := le_max_right t 0
    push_cast
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos h0, mul_le_mul_of_nonneg_right h5
      (mul_pos Real.pi_pos h0).le, mul_nonneg h6 (mul_pos Real.pi_pos h0).le]
  rcases integrable_const_iff.1 hc with h | h
  · exact (by positivity : (K ^ 3)⁻¹ ≠ 0) h
  · simpa using measure_lt_top (volume : Measure ℝ) Set.univ

end FurtherTheorems.AndersenKashaev

end
