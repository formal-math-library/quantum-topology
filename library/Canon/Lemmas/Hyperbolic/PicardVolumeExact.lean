/-
The volume of the half Picard set.
-/
import Canon.Lemmas.Hyperbolic.PicardDomain
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# The volume of the half Picard set

The half Picard set `|Re z| ≤ 1/2`, `0 ≤ Im z ≤ 1/2`, `|z|² + t² ≥ 1` has hyperbolic volume
`(2/3) Λ(π/4)`, where `Λ` is the Lobachevsky function, and so has its interior.

The volume is the integral of `1 / (2 (1 - |w|²))` over the half square.  In polar coordinates
the half square is `0 ≤ θ ≤ π`, `r ≤ 1 / (2 m(θ))`, where `m(θ)` is the larger of `|cos θ|` and
`|sin θ|`, and the radial integral is `-(1/4) log (1 - 1 / (4 m(θ)²))`.  This function of `θ` has
period `π/2`, and on `[-π/4, π/4]` it is `-(1/4) log (1 - 1 / (4 cos² θ))`, whose integral over
`[0, π/4]` is `(1/6) Λ(π/4)`.
-/

open MeasureTheory Set intervalIntegral
open scoped ENNReal Real Interval

namespace Hyperbolic

/-! ### An integral -/

/-- `Λ(3π/4) = -Λ(π/4)`. -/
theorem lobachevsky_three_mul_pi_div_four :
    lobachevsky (3 * π / 4) = -lobachevsky (π / 4) := by
  have e : 3 * π / 4 = -(π / 4) + π := by ring
  rw [e, lobachevsky_add_pi, lobachevsky_neg]

/-- The function `log (1 - 1 / (4 cos² θ))` is integrable on `[0, π/4]`. -/
theorem intervalIntegrable_log_one_sub_inv_four_mul_cos_sq_pi_div_four :
    IntervalIntegrable (fun θ : ℝ => Real.log (1 - 1 / (4 * Real.cos θ ^ 2))) volume 0 (π / 4) :=
  intervalIntegrable_log_one_sub_inv_four_mul_cos_sq.mono_set
    (uIcc_subset_uIcc_left (by
      rw [uIcc_of_le (by positivity)]
      exact ⟨by positivity, by linarith [Real.pi_pos]⟩))

/-- `∫_0^{π/4} log (1 - 1 / (4 cos² θ)) dθ = -(2/3) Λ(π/4)`. -/
theorem integral_log_one_sub_inv_four_mul_cos_sq_pi_div_four :
    ∫ θ in (0 : ℝ)..π / 4, Real.log (1 - 1 / (4 * Real.cos θ ^ 2)) =
      -(2 / 3) * lobachevsky (π / 4) := by
  have hpi := Real.pi_pos
  have hcongr : ∫ θ in (0 : ℝ)..π / 4, Real.log (1 - 1 / (4 * Real.cos θ ^ 2)) =
      ∫ θ in (0 : ℝ)..π / 4, (Real.log |2 * Real.sin (3 * θ)| - Real.log |2 * Real.sin θ| -
        2 * Real.log |2 * Real.sin (θ + π / 2)|) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
    rw [uIoc_of_le (by positivity)] at hθ
    exact log_one_sub_inv_four_mul_cos_sq hθ.1 (by linarith [hθ.2])
  have h1 : IntervalIntegrable (fun θ : ℝ => Real.log |2 * Real.sin (3 * θ)|) volume 0 (π / 4) := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (3 * 0) (3 * (π / 4))).comp_mul_left
      (c := 3)
    simpa using h
  have h2 : IntervalIntegrable (fun θ : ℝ => Real.log |2 * Real.sin (θ + π / 2)|) volume 0
      (π / 4) := by
    have h := (intervalIntegrable_log_abs_two_mul_sin (0 + π / 2)
      (π / 4 + π / 2)).comp_add_right (π / 2)
    simpa using h
  have e1 : ∫ θ in (0 : ℝ)..π / 4, Real.log |2 * Real.sin (3 * θ)| =
      lobachevsky (π / 4) / 3 := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := π / 4)
      (fun u : ℝ => Real.log |2 * Real.sin u|) (c := 3) (by norm_num)
    rw [h, integral_log_abs_two_mul_sin_eq_sub]
    have e : (3 : ℝ) * (π / 4) = 3 * π / 4 := by ring
    rw [mul_zero, e, lobachevsky_zero, lobachevsky_three_mul_pi_div_four, smul_eq_mul]
    ring
  have e2 : ∫ θ in (0 : ℝ)..π / 4, Real.log |2 * Real.sin (θ + π / 2)| =
      lobachevsky (π / 4) := by
    have h := integral_comp_add_right (a := 0) (b := π / 4)
      (fun u : ℝ => Real.log |2 * Real.sin u|) (π / 2)
    rw [h, integral_log_abs_two_mul_sin_eq_sub, zero_add, lobachevsky_pi_div_two]
    have e : π / 4 + π / 2 = 3 * π / 4 := by ring
    rw [e, lobachevsky_three_mul_pi_div_four]
    ring
  rw [hcongr, integral_sub (h1.sub (intervalIntegrable_log_abs_two_mul_sin 0 _))
    (h2.const_mul 2), integral_sub h1 (intervalIntegrable_log_abs_two_mul_sin 0 _),
    intervalIntegral.integral_const_mul, e1, e2, integral_log_abs_two_mul_sin_eq_sub,
    lobachevsky_zero]
  ring

/-- **Numerical value of `Λ(π/4)`**: `0.4579 < Λ(π/4) < 0.4582`. -/
theorem lobachevsky_pi_div_four_bounds :
    0.4579 < lobachevsky (π / 4) ∧ lobachevsky (π / 4) < 0.4582 := by
  have ha : (3141592 / 4000000 : ℝ) < π / 4 := by
    have := Real.pi_gt_d6
    linarith
  have hb : π / 4 < (3141593 / 4000000 : ℝ) := by
    have := Real.pi_lt_d6
    linarith
  have h0 : (0 : ℝ) < π / 4 := by positivity
  obtain ⟨hlo, hhi⟩ := lobachevsky_bounds h0 (by linarith)
  have e2 : 2 * (π / 4) = π / 3 * (3 / 2) := by ring
  have hlog : Real.log (2 * (π / 4)) = Real.log (π / 3) + Real.log (3 / 2) := by
    rw [e2, Real.log_mul (by positivity) (by norm_num)]
  rw [hlog] at hlo hhi
  -- bounds for `log (π / 3)`
  have hxl : (1 : ℝ) + 141592 / 3000000 < π / 3 := by
    have := Real.pi_gt_d6
    linarith
  have hxh : π / 3 < (1 : ℝ) + 141593 / 3000000 := by
    have := Real.pi_lt_d6
    linarith
  have hL1 : Real.log (1 + 141592 / 3000000) ≤ Real.log (π / 3) :=
    Real.log_le_log (by norm_num) hxl.le
  have hL2 : Real.log (π / 3) ≤ Real.log (1 + 141593 / 3000000) :=
    Real.log_le_log (by positivity) hxh.le
  have hU := (log_one_add_bounds (x := 141593 / 3000000) (by norm_num) (by norm_num)).2
  have hL := (log_one_add_bounds (x := 141592 / 3000000) (by norm_num) (by norm_num)).1
  have hUn : Real.log (π / 3) ≤ 4611791 / 100000000 := by
    refine le_trans hL2 (le_trans hU ?_)
    norm_num
  have hLn : (4611709 / 100000000 : ℝ) ≤ Real.log (π / 3) := by
    refine le_trans ?_ (le_trans hL hL1)
    norm_num
  -- bounds for `log (3 / 2)`
  have h32 := Real.abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ))
    (by rw [abs_of_pos (by norm_num)]; norm_num) 10
  have e32 : Real.log (1 - 1 / 3) = -Real.log (3 / 2) := by
    rw [show (1 - 1 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [e32, abs_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)] at h32
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h32
  norm_num at h32
  obtain ⟨h32a, h32b⟩ := abs_le.mp h32
  have hVn : Real.log (3 / 2) ≤ 405473 / 1000000 := by linarith
  have hWn : (405455 / 1000000 : ℝ) ≤ Real.log (3 / 2) := by linarith
  -- powers of `π / 4`
  have hpa : ∀ n : ℕ, (3141592 / 4000000 : ℝ) ^ n ≤ (π / 4) ^ n := fun n =>
    pow_le_pow_left₀ (by norm_num) ha.le n
  have hpb : ∀ n : ℕ, (π / 4) ^ n ≤ (3141593 / 4000000 : ℝ) ^ n := fun n =>
    pow_le_pow_left₀ h0.le hb.le n
  constructor
  · have hm : (3141592 / 4000000 : ℝ) * (1 - (4611791 / 100000000 + 405473 / 1000000)) ≤
        π / 4 * (1 - (Real.log (π / 3) + Real.log (3 / 2))) :=
      mul_le_mul ha.le (by linarith) (by norm_num) h0.le
    have k3 := hpa 3
    have k5 := hpa 5
    have k7 := hpb 7
    have hnum : (0.4579 : ℝ) < (3141592 / 4000000 : ℝ) *
        (1 - (4611791 / 100000000 + 405473 / 1000000)) +
        (3141592 / 4000000 : ℝ) ^ 3 / 18 + (3141592 / 4000000 : ℝ) ^ 5 / 900 -
        (3141593 / 4000000 : ℝ) ^ 7 / 4200 := by
      norm_num
    linarith
  · have hm : π / 4 * (1 - (Real.log (π / 3) + Real.log (3 / 2))) ≤
        (3141593 / 4000000 : ℝ) * (1 - (4611709 / 100000000 + 405455 / 1000000)) :=
      mul_le_mul hb.le (by linarith) (by linarith) (by norm_num)
    have k3 := hpb 3
    have k5 := hpb 5
    have k7 := hpb 7
    have hnum : (3141593 / 4000000 : ℝ) * (1 - (4611709 / 100000000 + 405455 / 1000000)) +
        (3141593 / 4000000 : ℝ) ^ 3 / 18 + (3141593 / 4000000 : ℝ) ^ 5 / 900 +
        (3141593 / 4000000 : ℝ) ^ 7 / 1260 < (0.4582 : ℝ) := by
      norm_num
    linarith

/-- `18.31 < 40 Λ(π/4) < 18.33`. -/
theorem forty_mul_lobachevsky_pi_div_four_bounds :
    18.31 < 40 * lobachevsky (π / 4) ∧ 40 * lobachevsky (π / 4) < 18.33 := by
  obtain ⟨h1, h2⟩ := lobachevsky_pi_div_four_bounds
  constructor
  · linarith
  · linarith

namespace Picard

open UpperHalfSpace TetrahedronAux

/-! ### The angular density -/

/-- The larger of `|cos θ|` and `|sin θ|`: the half square is `r ≤ 1 / (2 m(θ))` in polar
coordinates `(r, θ)` with `0 ≤ θ ≤ π`. -/
noncomputable def maxAbs (θ : ℝ) : ℝ :=
  max |Real.cos θ| |Real.sin θ|

/-- The larger of `|cos θ|` and `|sin θ|` is greater than `1/2`. -/
theorem half_lt_maxAbs (θ : ℝ) : 1 / 2 < maxAbs θ := by
  by_contra h
  rw [not_lt, maxAbs, max_le_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : Real.cos θ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h4 : Real.sin θ ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- The larger of `|cos θ|` and `|sin θ|` is positive. -/
theorem maxAbs_pos (θ : ℝ) : 0 < maxAbs θ :=
  lt_trans (by norm_num) (half_lt_maxAbs θ)

/-- The larger of `|cos θ|` and `|sin θ|` has period `π/2` in `θ`. -/
theorem periodic_maxAbs : Function.Periodic maxAbs (π / 2) := by
  intro θ
  rw [maxAbs, maxAbs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg, max_comm]

/-- For `-π/4 ≤ θ ≤ π/4` the larger of `|cos θ|` and `|sin θ|` is `cos θ`. -/
theorem maxAbs_eq_of_mem {θ : ℝ} (h : θ ∈ Icc (-(π / 4)) (π / 4)) : maxAbs θ = Real.cos θ := by
  have hpi := Real.pi_pos
  have hc : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩
  have h1 : 0 ≤ Real.cos (θ + π / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩
  have h2 : 0 ≤ Real.cos (θ - π / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h1
  rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four] at h2
  have hs : (0 : ℝ) < √2 / 2 := by positivity
  have h3 : Real.sin θ ≤ Real.cos θ := by
    have := (mul_nonneg_iff_of_pos_right hs).1
      (by linarith : 0 ≤ (Real.cos θ - Real.sin θ) * (√2 / 2))
    linarith
  have h4 : -Real.cos θ ≤ Real.sin θ := by
    have := (mul_nonneg_iff_of_pos_right hs).1
      (by linarith : 0 ≤ (Real.cos θ + Real.sin θ) * (√2 / 2))
    linarith
  rw [maxAbs, abs_of_nonneg hc, max_eq_left (abs_le.2 ⟨h4, h3⟩)]

/-- The angular density of the volume of the half Picard set: the integral of
`r / (2 (1 - r²))` along the ray of direction `θ` inside the half square, for `0 ≤ θ ≤ π`. -/
noncomputable def halfSquareDensity (θ : ℝ) : ℝ :=
  -(1 / 4) * Real.log (1 - 1 / (4 * maxAbs θ ^ 2))

/-- The angular density is nonnegative. -/
theorem halfSquareDensity_nonneg (θ : ℝ) : 0 ≤ halfSquareDensity θ := by
  have hm := half_lt_maxAbs θ
  have h1 : 1 / (4 * maxAbs θ ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have h2 : 0 < 1 / (4 * maxAbs θ ^ 2) := by positivity
  have := Real.log_nonpos (x := 1 - 1 / (4 * maxAbs θ ^ 2)) (by linarith) (by linarith)
  rw [halfSquareDensity]
  nlinarith

/-- The angular density has period `π/2`. -/
theorem periodic_halfSquareDensity : Function.Periodic halfSquareDensity (π / 2) := by
  intro θ
  rw [halfSquareDensity, halfSquareDensity, periodic_maxAbs θ]

/-- For `-π/4 ≤ θ ≤ π/4` the angular density is `-(1/4) log (1 - 1 / (4 cos² θ))`. -/
theorem halfSquareDensity_eq_of_mem {θ : ℝ} (h : θ ∈ Icc (-(π / 4)) (π / 4)) :
    halfSquareDensity θ = -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos θ ^ 2)) := by
  rw [halfSquareDensity, maxAbs_eq_of_mem h]

/-- The function `-(1/4) log (1 - 1 / (4 cos² φ))` is integrable on `[-π/4, π/4]`. -/
theorem intervalIntegrable_neg_quarter_log :
    IntervalIntegrable (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2))) volume
      (-(π / 4)) (π / 4) := by
  have h1 := intervalIntegrable_log_one_sub_inv_four_mul_cos_sq_pi_div_four.const_mul
    (-(1 / 4) : ℝ)
  have h2 : IntervalIntegrable (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))
      volume (-(π / 4)) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (a := 0) (b := π / 4)
      (f := fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))).1 h1
    simp only [Real.cos_neg, neg_zero] at this
    exact this.symm
  exact h2.trans h1

/-- `∫_{-π/4}^{π/4} -(1/4) log (1 - 1 / (4 cos² φ)) dφ = Λ(π/4) / 3`. -/
theorem integral_neg_quarter_log :
    ∫ φ in (-(π / 4))..π / 4, -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)) =
      lobachevsky (π / 4) / 3 := by
  have h1 := intervalIntegrable_log_one_sub_inv_four_mul_cos_sq_pi_div_four.const_mul
    (-(1 / 4) : ℝ)
  have h2 : IntervalIntegrable (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))
      volume (-(π / 4)) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (a := 0) (b := π / 4)
      (f := fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))).1 h1
    simp only [Real.cos_neg, neg_zero] at this
    exact this.symm
  have v1 : ∫ φ in (0 : ℝ)..π / 4, -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)) =
      lobachevsky (π / 4) / 6 := by
    rw [intervalIntegral.integral_const_mul, integral_log_one_sub_inv_four_mul_cos_sq_pi_div_four]
    ring
  have v2 : ∫ φ in (-(π / 4))..0, -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)) =
      lobachevsky (π / 4) / 6 := by
    have := integral_comp_neg (a := 0) (b := π / 4)
      (fun φ : ℝ => -(1 / 4) * Real.log (1 - 1 / (4 * Real.cos φ ^ 2)))
    simp only [Real.cos_neg, neg_zero] at this
    rw [← this, v1]
  rw [← integral_add_adjacent_intervals h2 h1, v1, v2]
  ring

/-- The angular density is integrable on every interval. -/
theorem intervalIntegrable_halfSquareDensity (a b : ℝ) :
    IntervalIntegrable halfSquareDensity volume a b := by
  have hpi := Real.pi_pos
  refine periodic_halfSquareDensity.intervalIntegrable (by positivity) (t := -(π / 4)) ?_ a b
  have e : -(π / 4) + π / 2 = π / 4 := by ring
  rw [e]
  refine intervalIntegrable_neg_quarter_log.congr fun θ hθ => ?_
  rw [uIoc_of_le (by linarith)] at hθ
  exact (halfSquareDensity_eq_of_mem (Ioc_subset_Icc_self hθ)).symm

/-- The angular density integrates to `(2/3) Λ(π/4)` over a half turn. -/
theorem integral_halfSquareDensity :
    ∫ θ in (0 : ℝ)..π, halfSquareDensity θ = 2 / 3 * lobachevsky (π / 4) := by
  have hpi := Real.pi_pos
  have h1 : ∫ θ in (-(π / 4))..-(π / 4) + π / 2, halfSquareDensity θ =
      lobachevsky (π / 4) / 3 := by
    have e : -(π / 4) + π / 2 = π / 4 := by ring
    rw [e, ← integral_neg_quarter_log]
    refine integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith)] at hθ
    exact halfSquareDensity_eq_of_mem hθ
  have h2 := periodic_halfSquareDensity.intervalIntegral_add_zsmul_eq 2 0
    intervalIntegrable_halfSquareDensity
  have e : (0 : ℝ) + (2 : ℤ) • (π / 2) = π := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, periodic_halfSquareDensity.intervalIntegral_add_eq 0 (-(π / 4)), h1] at h2
  rw [h2, zsmul_eq_mul]
  push_cast
  ring

/-! ### The integral over the half square -/

/-- A point with polar coordinates `(r, θ)`, `r > 0` and `sin θ ≥ 0`, lies in the half square
exactly when `r ≤ 1 / (2 m(θ))`. -/
theorem polar_mem_halfSquare_iff {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∈ halfSquare ↔ r ≤ 1 / (2 * maxAbs θ) := by
  have hm := maxAbs_pos θ
  have hre : ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).re = r * Real.cos θ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]
  have him : ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).im = r * Real.sin θ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]
  have hmax : r * maxAbs θ ≤ 1 / 2 ↔ |r * Real.cos θ| ≤ 1 / 2 ∧ r * Real.sin θ ≤ 1 / 2 := by
    rw [maxAbs, mul_max_of_nonneg _ _ hr.le, max_le_iff, abs_mul, abs_of_pos hr,
      abs_of_nonneg hθ]
  rw [le_div_iff₀ (by positivity), show r * (2 * maxAbs θ) ≤ 1 ↔ r * maxAbs θ ≤ 1 / 2 by
    constructor <;> intro h <;> linarith, hmax]
  show (|_| ≤ 1 / 2 ∧ 0 ≤ _ ∧ _ ≤ 1 / 2) ↔ _
  rw [hre, him]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mul_nonneg hr.le hθ, h.2⟩⟩

/-- A point with polar coordinates `(r, θ)`, `r > 0` and `sin θ < 0`, is not in the half
square. -/
theorem polar_notMem_halfSquare {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : Real.sin θ < 0) :
    (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) ∉ halfSquare := by
  have him : ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)).im = r * Real.sin θ := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero, zero_add]
  rintro ⟨-, h, -⟩
  rw [him] at h
  nlinarith

/-- The radial integral of the density over the part of the ray of direction `θ` inside the half
square, for `sin θ ≥ 0`. -/
theorem lintegral_ray_halfSquare {θ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * halfSquare.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      ENNReal.ofReal (halfSquareDensity θ) := by
  have hm := maxAbs_pos θ
  have hm2 := half_lt_maxAbs θ
  set R : ℝ := 1 / (2 * maxAbs θ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R < 1 := by
    rw [hR, div_lt_one (by positivity)]
    linarith
  have hRsq : R ^ 2 = 1 / (4 * maxAbs θ ^ 2) := by
    rw [hR, div_pow]
    ring
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * halfSquare.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) =
      (Ioc 0 R).indicator (fun r : ℝ => ENNReal.ofReal (r / (2 * (1 - r ^ 2)))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hrR : r ≤ R
    · rw [indicator_of_mem ((polar_mem_halfSquare_iff hr0 hθ).2 hrR),
        indicator_of_mem (show r ∈ Ioc 0 R from ⟨hr0, hrR⟩), normSq_polar,
        ← ENNReal.ofReal_mul hr0.le]
      congr 1
      ring
    · rw [indicator_of_notMem (fun h => hrR ((polar_mem_halfSquare_iff hr0 hθ).1 h)),
        indicator_of_notMem (fun h : r ∈ Ioc 0 R => hrR h.2), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self, lintegral_Ioc_div_one_sub_sq hR0 hR1, hRsq,
    halfSquareDensity]

/-- The radial integral of the density over the part of the ray of direction `θ` inside the half
square vanishes for `sin θ < 0`: the ray does not meet the half square. -/
theorem lintegral_ray_halfSquare_of_neg {θ : ℝ} (hθ : Real.sin θ < 0) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * halfSquare.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = 0 := by
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * halfSquare.indicator
        (fun z : ℂ => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))))
        ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) = 0 := fun r hr => by
    rw [indicator_of_notMem (polar_notMem_halfSquare hr hθ), mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_zero]

/-- The integral of `1 / (2 (1 - |w|²))` over the half square is `(2/3) Λ(π/4)`. -/
theorem lintegral_halfSquare :
    ∫⁻ w in halfSquare, ENNReal.ofReal (1 / (2 * (1 - Complex.normSq w))) =
      ENNReal.ofReal (2 / 3 * lobachevsky (π / 4)) := by
  have hpi := Real.pi_pos
  have hsq := isClosed_halfSquare.measurableSet
  set G : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (2 * (1 - Complex.normSq z))) with hG
  have hGm : Measurable G :=
    ENNReal.measurable_ofReal.comp (measurable_const.div
      (measurable_const.mul (measurable_const.sub Complex.continuous_normSq.measurable)))
  have hFm : Measurable (halfSquare.indicator G) := hGm.indicator hsq
  have hsymm : Measurable fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ) := by
    have : (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      funext p
      exact Complex.polarCoord_symm_apply p
    rw [this]
    fun_prop
  have hKm : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • halfSquare.indicator G (Complex.polarCoord.symm p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).smul (hFm.comp hsymm)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  rw [← lintegral_indicator hsq, ← Complex.lintegral_comp_polarCoord_symm,
    htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hKm.aemeasurable]
  have hinner : ∀ θ ∈ Ioo (-π) π,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • halfSquare.indicator G
        (Complex.polarCoord.symm (r, θ))) =
      (Ici (0 : ℝ)).indicator (fun θ => ENNReal.ofReal (halfSquareDensity θ)) θ := by
    intro θ hθ
    have e : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r • halfSquare.indicator G
        (Complex.polarCoord.symm (r, θ))) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * halfSquare.indicator G
          ((r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)) := by
      refine lintegral_congr fun r => ?_
      rw [Complex.polarCoord_symm_apply, smul_eq_mul]
    rw [e]
    by_cases h0 : 0 ≤ θ
    · rw [indicator_of_mem (mem_Ici.2 h0)]
      exact lintegral_ray_halfSquare (Real.sin_nonneg_of_nonneg_of_le_pi h0 hθ.2.le)
    · rw [indicator_of_notMem (fun h => h0 (mem_Ici.1 h))]
      exact lintegral_ray_halfSquare_of_neg
        (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 h0) hθ.1)
  have hint : IntegrableOn halfSquareDensity (Ioc 0 π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).1
      (intervalIntegrable_halfSquareDensity 0 π)
  have hset : Ici (0 : ℝ) ∩ Ioo (-π) π = Ico 0 π := by
    ext θ
    simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith, h.2⟩⟩
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_indicator measurableSet_Ici,
    hset, restrict_Ico_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall halfSquareDensity_nonneg),
    ← intervalIntegral.integral_of_le hpi.le, integral_halfSquareDensity]

/-! ### The volume of the half Picard set and of its interior -/

/-- The half Picard set has hyperbolic volume `(2/3) Λ(π/4)`. -/
theorem volume_halfSet : volume halfSet = ENNReal.ofReal (2 / 3 * lobachevsky (π / 4)) := by
  have hlt : ∀ w ∈ halfSquare, 0 < 1 - Complex.normSq w := fun w hw => by
    obtain ⟨h1, h2, h3⟩ := hw
    rw [abs_le] at h1
    rw [Complex.normSq_apply]
    nlinarith
  have hset : halfSet = {p : UpperHalfSpace | p.z ∈ halfSquare ∧
      √(1 - Complex.normSq p.z) ≤ p.t} := by
    ext p
    refine and_congr_right fun _ => ?_
    rw [Real.sqrt_le_left p.t_pos.le]
    constructor <;> intro h <;> linarith
  have hm : Measurable fun w : ℂ => √(1 - Complex.normSq w) :=
    (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  rw [hset, volume_setOf_mem_and_le isClosed_halfSquare.measurableSet hm
    fun w hw => Real.sqrt_pos.2 (hlt w hw), ← lintegral_halfSquare]
  refine setLIntegral_congr_fun isClosed_halfSquare.measurableSet fun w hw => ?_
  rw [Real.sq_sqrt (hlt w hw).le]

/-- A vertical line of the complex plane has area zero. -/
theorem volume_setOf_re_eq (c : ℝ) : volume {w : ℂ | w.re = c} = 0 := by
  have h : {w : ℂ | w.re = c} = Complex.measurableEquivRealProd ⁻¹' ({c} ×ˢ univ) := by
    ext w
    simp
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton c).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- A horizontal line of the complex plane has area zero. -/
theorem volume_setOf_im_eq (c : ℝ) : volume {w : ℂ | w.im = c} = 0 := by
  have h : {w : ℂ | w.im = c} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {c}) := by
    ext w
    simp
  rw [h, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton c)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- The graph of a measurable function over the boundary plane has hyperbolic volume zero. -/
theorem volume_setOf_t_eq {f : ℂ → ℝ} (hf : Measurable f) :
    volume {p : UpperHalfSpace | p.t = f p.z} = 0 := by
  rw [volume_eq_withDensity]
  refine withDensity_absolutelyContinuous _ _
    (measure_mono_null (t := {q : ℂ × ℝ | q.2 = f q.1}) ?_ ?_)
  · rintro _ ⟨p, hp, rfl⟩
    exact hp
  · have hm : MeasurableSet {q : ℂ × ℝ | q.2 = f q.1} :=
      measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
    rw [Measure.volume_eq_prod, Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun z => ?_
    have e : Prod.mk z ⁻¹' {q : ℂ × ℝ | q.2 = f q.1} = {f z} := by
      ext t
      simp
    show volume (Prod.mk z ⁻¹' {q : ℂ × ℝ | q.2 = f q.1}) = 0
    rw [e]
    exact Real.volume_singleton

/-- The open half Picard set has the hyperbolic volume of the half Picard set,
`(2/3) Λ(π/4)`: the two sets differ by a part of the unit hemisphere and of four vertical
planes. -/
theorem volume_halfSetInterior :
    volume halfSetInterior = ENNReal.ofReal (2 / 3 * lobachevsky (π / 4)) := by
  rw [← volume_halfSet]
  have hsub1 : halfSetInterior ⊆ halfSet := by
    rintro p ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1.le, h2.le, h3.le⟩, h4.le⟩
  set N : Set ℂ := {w | w.re = 1 / 2} ∪ {w | w.re = -(1 / 2)} ∪ {w | w.im = 0} ∪
    {w | w.im = 1 / 2} with hN
  have hN0 : volume N = 0 := by
    refine measure_union_null (measure_union_null (measure_union_null ?_ ?_) ?_) ?_
    · exact volume_setOf_re_eq _
    · exact volume_setOf_re_eq _
    · exact volume_setOf_im_eq _
    · exact volume_setOf_im_eq _
  have hm : Measurable fun w : ℂ => √(1 - Complex.normSq w) :=
    (measurable_const.sub Complex.continuous_normSq.measurable).sqrt
  have hsub2 : halfSet ⊆ halfSetInterior ∪ {p : UpperHalfSpace | p.z ∈ N} ∪
      {p : UpperHalfSpace | p.t = √(1 - Complex.normSq p.z)} := by
    rintro p ⟨⟨h1, h2, h3⟩, h4⟩
    rw [abs_le] at h1
    by_cases hz : p.z ∈ N
    · exact Or.inl (Or.inr hz)
    · have hz' : p.z.re ≠ 1 / 2 ∧ p.z.re ≠ -(1 / 2) ∧ p.z.im ≠ 0 ∧ p.z.im ≠ 1 / 2 := by
        refine ⟨fun h => hz ?_, fun h => hz ?_, fun h => hz ?_, fun h => hz ?_⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      obtain ⟨n1, n2, n3, n4⟩ := hz'
      rcases h4.lt_or_eq with h5 | h5
      · refine Or.inl (Or.inl ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_, h5⟩)
        · exact lt_of_le_of_ne (by linarith [h1.1]) (fun h => n2 h.symm)
        · exact lt_of_le_of_ne h1.2 n1
        · exact lt_of_le_of_ne h2 (fun h => n3 h.symm)
        · exact lt_of_le_of_ne h3 n4
      · refine Or.inr ?_
        show p.t = √(1 - Complex.normSq p.z)
        have e : 1 - Complex.normSq p.z = p.t ^ 2 := by linarith
        rw [e, Real.sqrt_sq p.t_pos.le]
  refine le_antisymm (measure_mono hsub1) ?_
  refine (measure_mono hsub2).trans ((measure_union_le _ _).trans ?_)
  rw [volume_setOf_t_eq hm, add_zero]
  refine (measure_union_le _ _).trans ?_
  rw [volume_setOf_z_mem_eq_zero hN0, add_zero]

end Picard

end Hyperbolic
