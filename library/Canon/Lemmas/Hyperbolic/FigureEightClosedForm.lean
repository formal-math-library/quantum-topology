/-
The closed form of the volume function of the figure-eight knot.
-/
import Canon.Lemmas.Hyperbolic.FigureEightLongitude
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The closed form of the integral of `log |l|` for the figure-eight knot

For `0 ≤ y ≤ π/3` let `θ = arccos (cos 2y - 1/2) / 2`, so that `cos 2θ = cos 2y - 1/2` and
`4 sin (θ + y) sin (θ - y) = 1`.  The root `l = c - √(c² - 1)`, `c = cos 4y - cos 2y - 1`, of
`l + l⁻¹ = 2c` has modulus `sin (θ + y) / sin (θ - y)`, and
`6 Λ(π/3) - 2 ∫_0^y log |l| = 2 (Λ(θ + y) + Λ(θ - y))`.  At `y = π/3` both sides vanish.
-/

open Real MeasureTheory intervalIntegral

namespace Hyperbolic

namespace FigureEightLongitude

/-! ### The angle `θ` -/

/-- For `|y| ≤ π/3` the number `cos 2y - 1/2` lies in `[-1, 1/2]`. -/
theorem cos_two_mul_sub_half_mem {y : ℝ} (hy : |y| ≤ π / 3) :
    -1 ≤ cos (2 * y) - 1 / 2 ∧ cos (2 * y) - 1 / 2 ≤ 1 / 2 :=
  ⟨by linarith [neg_half_le_cos_two_mul hy], by linarith [Real.cos_le_one (2 * y)]⟩

/-- For `|y| ≤ π/3` the angle `θ = arccos (cos 2y - 1/2) / 2` has `cos 2θ = cos 2y - 1/2`. -/
theorem cos_two_mul_angle {y : ℝ} (hy : |y| ≤ π / 3) :
    cos (2 * (arccos (cos (2 * y) - 1 / 2) / 2)) = cos (2 * y) - 1 / 2 := by
  obtain ⟨h1, h2⟩ := cos_two_mul_sub_half_mem hy
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact Real.cos_arccos h1 (by linarith)

/-- For `|y| ≤ π/3` the angle `θ = arccos (cos 2y - 1/2) / 2` lies in `[π/6, π/2]`. -/
theorem angle_mem {y : ℝ} (hy : |y| ≤ π / 3) :
    π / 6 ≤ arccos (cos (2 * y) - 1 / 2) / 2 ∧ arccos (cos (2 * y) - 1 / 2) / 2 ≤ π / 2 := by
  obtain ⟨-, h2⟩ := cos_two_mul_sub_half_mem hy
  have e : arccos (1 / 2) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have h3 : π / 3 ≤ arccos (cos (2 * y) - 1 / 2) := by
    have h := Real.arccos_le_arccos h2
    rwa [e] at h
  have h4 := Real.arccos_le_pi (cos (2 * y) - 1 / 2)
  constructor <;> linarith

/-- For `|y| ≤ π/3` and `θ = arccos (cos 2y - 1/2) / 2`: `sin (θ + y) sin (θ - y) = 1/4`. -/
theorem sin_add_mul_sin_sub {y : ℝ} (hy : |y| ≤ π / 3) :
    sin (arccos (cos (2 * y) - 1 / 2) / 2 + y) * sin (arccos (cos (2 * y) - 1 / 2) / 2 - y) =
      1 / 4 := by
  have h := cos_two_mul_angle hy
  generalize arccos (cos (2 * y) - 1 / 2) / 2 = θ at h ⊢
  have h1 := Real.cos_sub_cos (2 * y) (2 * θ)
  rw [show (2 * y + 2 * θ) / 2 = θ + y by ring, show (2 * y - 2 * θ) / 2 = -(θ - y) by ring,
    Real.sin_neg] at h1
  linarith

/-- For `0 ≤ y ≤ π/3` and `θ = arccos (cos 2y - 1/2) / 2`: `sin (θ + y) > 0`. -/
theorem sin_add_pos {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 3) :
    0 < sin (arccos (cos (2 * y) - 1 / 2) / 2 + y) := by
  obtain ⟨h1, h2⟩ := angle_mem (y := y) (by rwa [abs_of_nonneg h0])
  have hpi := Real.pi_pos
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

/-- For `0 ≤ y ≤ π/3` and `θ = arccos (cos 2y - 1/2) / 2`: `sin (θ - y) > 0`. -/
theorem sin_sub_pos {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 3) :
    0 < sin (arccos (cos (2 * y) - 1 / 2) / 2 - y) := by
  have h1 := sin_add_pos h0 hy
  have h2 := sin_add_mul_sin_sub (y := y) (by rwa [abs_of_nonneg h0])
  by_contra h
  have h3 : sin (arccos (cos (2 * y) - 1 / 2) / 2 + y) *
      sin (arccos (cos (2 * y) - 1 / 2) / 2 - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1.le (not_lt.1 h)
  linarith

/-- For `0 ≤ y ≤ π/3` and `θ = arccos (cos 2y - 1/2) / 2`: `sin (θ - y) ≤ sin (θ + y)`. -/
theorem sin_sub_le_sin_add {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 3) :
    sin (arccos (cos (2 * y) - 1 / 2) / 2 - y) ≤ sin (arccos (cos (2 * y) - 1 / 2) / 2 + y) := by
  obtain ⟨h1, h2⟩ := angle_mem (y := y) (by rwa [abs_of_nonneg h0])
  generalize arccos (cos (2 * y) - 1 / 2) / 2 = θ at h1 h2 ⊢
  have hpi := Real.pi_pos
  have h := Real.sin_sub_sin (θ + y) (θ - y)
  rw [show (θ + y - (θ - y)) / 2 = y by ring, show (θ + y + (θ - y)) / 2 = θ by ring] at h
  have hs : 0 ≤ sin y := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc : 0 ≤ cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2
  nlinarith [mul_nonneg hs hc]

/-! ### The modulus of the root -/

variable {Z : ℝ → ℂ}

/-- For `0 ≤ y ≤ π/3` and `θ = arccos (cos 2y - 1/2) / 2`, the modulus of the root
`l = c - √(c² - 1)` is `sin (θ + y) / sin (θ - y)`. -/
theorem norm_eq_sin_div_sin
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 3) :
    ‖Z y‖ = sin (arccos (cos (2 * y) - 1 / 2) / 2 + y) /
      sin (arccos (cos (2 * y) - 1 / 2) / 2 - y) := by
  have hy' : |y| ≤ π / 3 := by rwa [abs_of_nonneg h0]
  have hL : ∀ t : ℝ, (fun t => cos (4 * t) - cos (2 * t) - 1 -
      √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1)) t =
      cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1) := fun _ => rfl
  have hle : cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1) ≤ -1 :=
    le_neg_one hL hy'
  have hadd : cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1) +
      (cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1))⁻¹ =
      2 * (cos (4 * y) - cos (2 * y) - 1) := add_inv hL hy'
  rw [norm_eq_abs hZ hy']
  generalize cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1) = l
    at hle hadd ⊢
  rw [abs_of_neg (by linarith)]
  -- the quotient of sines
  have hp := sin_add_pos h0 hy
  have hm := sin_sub_pos h0 hy
  have hprod := sin_add_mul_sin_sub hy'
  have hge := sin_sub_le_sin_add h0 hy
  have h2θ := cos_two_mul_angle hy'
  generalize arccos (cos (2 * y) - 1 / 2) / 2 = θ at hp hm hprod hge h2θ ⊢
  -- `r + r⁻¹ = -2c`
  have hsum : sin (θ + y) ^ 2 + sin (θ - y) ^ 2 = 1 - cos (2 * θ) * cos (2 * y) := by
    rw [Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq y]
  have h4 : cos (4 * y) = 2 * cos (2 * y) ^ 2 - 1 := by
    rw [show 4 * y = 2 * (2 * y) by ring, Real.cos_two_mul]
  set r := sin (θ + y) / sin (θ - y) with hr
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ hm]
    linarith
  have hrr : r + r⁻¹ = -(l + l⁻¹) := by
    rw [hadd, hr, inv_div, h4]
    have e1 : sin (θ + y) / sin (θ - y) = 4 * sin (θ + y) ^ 2 := by
      rw [div_eq_iff hm.ne']
      nlinarith
    have e2 : sin (θ - y) / sin (θ + y) = 4 * sin (θ - y) ^ 2 := by
      rw [div_eq_iff hp.ne']
      nlinarith
    rw [e1, e2]
    nlinarith
  have hl0 : l ≠ 0 := by linarith
  have hr0 : r ≠ 0 := by linarith
  have hkey : (r + l) * (r * l + 1) = 0 := by
    have h := hrr
    field_simp at h
    nlinarith
  rcases mul_eq_zero.1 hkey with h | h
  · linarith
  · nlinarith

/-! ### The closed form -/

/-- The Lobachevsky function is continuous. -/
theorem continuous_lobachevsky : Continuous lobachevsky := by
  have h : Continuous fun θ : ℝ => ∫ t in (0 : ℝ)..θ, log |2 * sin t| :=
    continuous_primitive (fun a b => intervalIntegrable_log_abs_two_mul_sin a b) 0
  exact h.neg

/-- Where `sin θ > 0` the Lobachevsky function has the derivative `-log (2 sin θ)`. -/
theorem hasDerivAt_lobachevsky_of_sin_pos {θ : ℝ} (h : 0 < sin θ) :
    HasDerivAt lobachevsky (-log (2 * sin θ)) θ := by
  have hmeas : Measurable fun t : ℝ => log |2 * sin t| :=
    Real.measurable_log.comp (_root_.continuous_abs.measurable.comp
      (measurable_const.mul Real.measurable_sin))
  have hcont : ContinuousAt (fun t : ℝ => log |2 * sin t|) θ := by
    refine ContinuousAt.log ?_ (by simpa using h.ne')
    exact (continuous_const.mul Real.continuous_sin).abs.continuousAt
  have hd := (integral_hasDerivAt_right (intervalIntegrable_log_abs_two_mul_sin 0 θ)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).neg
  rwa [abs_of_pos (by positivity)] at hd

/-- For `0 ≤ y < π/3` the function `y ↦ 2 (Λ(θ + y) + Λ(θ - y))`, `θ = arccos (cos 2y - 1/2) / 2`,
has the derivative `-2 log |l|`, where `l = c - √(c² - 1)`. -/
theorem hasDerivAt_two_mul_lobachevsky_add
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (h0 : 0 ≤ y) (hy : y < π / 3) :
    HasDerivAt
      (fun u : ℝ => 2 * (lobachevsky (arccos (cos (2 * u) - 1 / 2) / 2 + u) +
        lobachevsky (arccos (cos (2 * u) - 1 / 2) / 2 - u)))
      (-(2 * log ‖Z y‖)) y := by
  have hy' : |y| < π / 3 := by rwa [abs_of_nonneg h0]
  have hnorm := norm_eq_sin_div_sin hZ h0 hy.le
  have hp := sin_add_pos h0 hy.le
  have hm := sin_sub_pos h0 hy.le
  have hprod := sin_add_mul_sin_sub hy'.le
  -- the angle is differentiable at `y`
  have hx1 : cos (2 * y) - 1 / 2 ≠ -1 := by
    linarith [neg_half_lt_cos_two_mul hy']
  have hx2 : cos (2 * y) - 1 / 2 ≠ 1 := by
    linarith [Real.cos_le_one (2 * y)]
  have hin : HasDerivAt (fun u : ℝ => cos (2 * u) - 1 / 2) (-sin (2 * y) * 2) y := by
    have h1 : HasDerivAt (fun u : ℝ => 2 * u) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_cos (2 * y)).comp y h1).sub_const (1 / 2)
  have hac : HasDerivAt (fun u : ℝ => arccos (cos (2 * u) - 1 / 2))
      (-(1 / √(1 - (cos (2 * y) - 1 / 2) ^ 2)) * (-sin (2 * y) * 2)) y :=
    HasDerivAt.comp (h₂ := arccos) y (Real.hasDerivAt_arccos hx1 hx2) hin
  have hθ : HasDerivAt (fun u : ℝ => arccos (cos (2 * u) - 1 / 2) / 2)
      (-(1 / √(1 - (cos (2 * y) - 1 / 2) ^ 2)) * (-sin (2 * y) * 2) / 2) y :=
    hac.div_const 2
  generalize -(1 / √(1 - (cos (2 * y) - 1 / 2) ^ 2)) * (-sin (2 * y) * 2) / 2 = θ' at hθ
  have hip : HasDerivAt (fun u : ℝ => arccos (cos (2 * u) - 1 / 2) / 2 + u) (θ' + 1) y :=
    hθ.add (hasDerivAt_id' y)
  have him : HasDerivAt (fun u : ℝ => arccos (cos (2 * u) - 1 / 2) / 2 - u) (θ' - 1) y :=
    hθ.sub (hasDerivAt_id' y)
  have hplus : HasDerivAt (fun u : ℝ => lobachevsky (arccos (cos (2 * u) - 1 / 2) / 2 + u))
      (-log (2 * sin (arccos (cos (2 * y) - 1 / 2) / 2 + y)) * (θ' + 1)) y :=
    HasDerivAt.comp (h₂ := lobachevsky) y (hasDerivAt_lobachevsky_of_sin_pos hp) hip
  have hminus : HasDerivAt (fun u : ℝ => lobachevsky (arccos (cos (2 * u) - 1 / 2) / 2 - u))
      (-log (2 * sin (arccos (cos (2 * y) - 1 / 2) / 2 - y)) * (θ' - 1)) y :=
    HasDerivAt.comp (h₂ := lobachevsky) y (hasDerivAt_lobachevsky_of_sin_pos hm) him
  have hsum := (hplus.add hminus).const_mul (2 : ℝ)
  refine hsum.congr_deriv ?_
  rw [hnorm, Real.log_div hp.ne' hm.ne', Real.log_mul two_ne_zero hp.ne',
    Real.log_mul two_ne_zero hm.ne']
  have hlog : log (sin (arccos (cos (2 * y) - 1 / 2) / 2 + y)) +
      log (sin (arccos (cos (2 * y) - 1 / 2) / 2 - y)) = -(2 * log 2) := by
    rw [← Real.log_mul hp.ne' hm.ne', hprod, show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num,
      Real.log_inv, Real.log_pow]
    push_cast
    ring
  linear_combination (-2 * θ') * hlog

/-- The closed form: for `0 ≤ y ≤ π/3` and `θ = arccos (cos 2y - 1/2) / 2`,
`6 Λ(π/3) - 2 ∫_0^y log |l| = 2 (Λ(θ + y) + Λ(θ - y))`, where `l = c - √(c² - 1)`. -/
theorem sub_two_mul_integral_log_norm_eq
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π / 3) :
    6 * lobachevsky (π / 3) - 2 * ∫ t in (0 : ℝ)..y, log ‖Z t‖ =
      2 * (lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 + y) +
        lobachevsky (arccos (cos (2 * y) - 1 / 2) / 2 - y)) := by
  have hpi := Real.pi_pos
  set H : ℝ → ℝ := fun u =>
    2 * (lobachevsky (arccos (cos (2 * u) - 1 / 2) / 2 + u) +
        lobachevsky (arccos (cos (2 * u) - 1 / 2) / 2 - u)) -
      (6 * lobachevsky (π / 3) - 2 * ∫ t in (0 : ℝ)..u, log ‖Z t‖) with hH
  have hcθ : Continuous fun u : ℝ => arccos (cos (2 * u) - 1 / 2) / 2 :=
    (Real.continuous_arccos.comp
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        continuous_const)).div_const 2
  have hcI : Continuous fun u : ℝ => ∫ t in (0 : ℝ)..u, log ‖Z t‖ :=
    continuous_primitive (fun a b => (continuous_log_norm hZ).intervalIntegrable a b) 0
  have hcont : Continuous H := by
    refine Continuous.sub ?_ (continuous_const.sub (continuous_const.mul hcI))
    exact continuous_const.mul ((continuous_lobachevsky.comp (hcθ.add continuous_id)).add
      (continuous_lobachevsky.comp (hcθ.sub continuous_id)))
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) (π / 3), HasDerivWithinAt H 0 (Set.Ici x) x := by
    intro x hx
    have h1 := hasDerivAt_two_mul_lobachevsky_add hZ hx.1 hx.2
    have h2 := hasDerivAt_sub_mul_integral_log_norm hZ (6 * lobachevsky (π / 3)) 2 x
    exact ((h1.sub h2).congr_deriv (by ring)).hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont.continuousOn hderiv y ⟨h0, hy⟩
  have hH0 : H 0 = 0 := by
    have e : arccos (1 / 2) = π / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
    simp only [hH, mul_zero, Real.cos_zero, add_zero, sub_zero, intervalIntegral.integral_same]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, e, show π / 3 / 2 = π / 6 by ring,
      lobachevsky_pi_div_six]
    ring
  rw [hH0] at hconst
  simp only [hH] at hconst
  linarith

/-- At `y = π/3`, where the cone structure degenerates to a Euclidean one,
`2 ∫_0^{π/3} log |l| = 6 Λ(π/3)`. -/
theorem two_mul_integral_log_norm_pi_div_three
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) :
    2 * ∫ t in (0 : ℝ)..(π / 3), log ‖Z t‖ = 6 * lobachevsky (π / 3) := by
  have hpi := Real.pi_pos
  have h := sub_two_mul_integral_log_norm_eq hZ (y := π / 3) (by positivity) le_rfl
  have e : arccos (cos (2 * (π / 3)) - 1 / 2) = π := by
    rw [show 2 * (π / 3) = 2 * π / 3 by ring, cos_two_pi_div_three,
      show (-(1 / 2) : ℝ) - 1 / 2 = -1 by norm_num, Real.arccos_neg_one]
  rw [e, show π / 2 + π / 3 = -(π / 6) + π by ring, show π / 2 - π / 3 = π / 6 by ring,
    lobachevsky_add_pi, lobachevsky_neg] at h
  linarith

end FigureEightLongitude

end Hyperbolic
