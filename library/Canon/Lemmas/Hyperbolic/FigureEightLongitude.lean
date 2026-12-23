/-
Calculus of the function `c - √(c² - 1)`, `c = cos 4y - cos 2y - 1`: the longitude eigenvalue of
the figure-eight knot on the geometric branch of its A-polynomial curve.
-/
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The longitude eigenvalue of the figure-eight knot: calculus lemmas

The A-polynomial of the figure-eight knot gives, over the meridian eigenvalue `m = exp (iy)`, the
equation `l + l⁻¹ = 2c` with `c = cos 4y - cos 2y - 1` for the eigenvalue `l` of the longitude.
The lemmas of this file concern a real function `L` that is given by the root
`L y = c - √(c² - 1)`; they are stated for an arbitrary function with that formula, so that they
apply to every definition with this body.

For `|y| ≤ π/3` one has `c ≤ -1`, so the root is real, `L y ≤ -1`, and `L y + (L y)⁻¹ = 2c`.  The
function `y ↦ A - k ∫_0^y log |L t| dt` has derivative `-k log |L y|` for `|y| < π/3`, and
`log |L y| = arcosh (1 + cos 2y - cos 4y)` is positive for `0 < |y| < π/3`.

The second half of the file concerns a complex function `Z` given by the same root with the
principal complex square root, `Z y = c - √(c² - 1)`.  It satisfies `Z y + (Z y)⁻¹ = 2c` for every
real `y`, is the real root for `|y| ≤ π/3`, and has modulus `1` where `c² ≤ 1`, in particular for
`π/3 ≤ y ≤ 2π/3`; the function `y ↦ A - k ∫_0^y log |Z t| dt` has derivative `-k log |Z y|`
everywhere.
-/

open Real MeasureTheory intervalIntegral

open scoped ComplexOrder

namespace Hyperbolic

namespace FigureEightLongitude

/-- `cos (2π/3) = -1/2`. -/
theorem cos_two_pi_div_three : cos (2 * π / 3) = -(1 / 2) := by
  have h : 2 * π / 3 = π - π / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- For `|y| ≤ π/3` the cosine of `2y` is at least `-1/2`. -/
theorem neg_half_le_cos_two_mul {y : ℝ} (hy : |y| ≤ π / 3) : -(1 / 2) ≤ cos (2 * y) := by
  have h2 : |2 * y| ≤ 2 * π / 3 := by
    rw [abs_mul, abs_two]
    linarith
  rw [← Real.cos_abs (2 * y), ← cos_two_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2

/-- For `|y| < π/3` the cosine of `2y` is larger than `-1/2`. -/
theorem neg_half_lt_cos_two_mul {y : ℝ} (hy : |y| < π / 3) : -(1 / 2) < cos (2 * y) := by
  have h2 : |2 * y| < 2 * π / 3 := by
    rw [abs_mul, abs_two]
    linarith
  rw [← Real.cos_abs (2 * y), ← cos_two_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2

/-- For `0 < |y| < π/3` the cosine of `2y` is smaller than `1`. -/
theorem cos_two_mul_lt_one {y : ℝ} (h0 : y ≠ 0) (hy : |y| < π / 3) : cos (2 * y) < 1 := by
  have h2 : |2 * y| < 2 * π / 3 := by
    rw [abs_mul, abs_two]
    linarith
  have h3 : 0 < |2 * y| := abs_pos.2 (mul_ne_zero two_ne_zero h0)
  rw [← Real.cos_abs (2 * y), ← Real.cos_zero]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) h3

/-- The coefficient `c = cos 4y - cos 2y - 1` as a polynomial in `cos 2y`. -/
theorem coeff_eq (y : ℝ) :
    cos (4 * y) - cos (2 * y) - 1 = 2 * cos (2 * y) ^ 2 - cos (2 * y) - 2 := by
  have h : cos (4 * y) = 2 * cos (2 * y) ^ 2 - 1 := by
    rw [show 4 * y = 2 * (2 * y) by ring, Real.cos_two_mul]
  rw [h]
  ring

/-- For `|y| ≤ π/3` the coefficient `c = cos 4y - cos 2y - 1` is at most `-1`. -/
theorem coeff_le_neg_one {y : ℝ} (hy : |y| ≤ π / 3) : cos (4 * y) - cos (2 * y) - 1 ≤ -1 := by
  rw [coeff_eq]
  nlinarith [neg_half_le_cos_two_mul hy, Real.cos_le_one (2 * y)]

/-- For `0 < |y| < π/3` the coefficient `c = cos 4y - cos 2y - 1` is smaller than `-1`. -/
theorem coeff_lt_neg_one {y : ℝ} (h0 : y ≠ 0) (hy : |y| < π / 3) :
    cos (4 * y) - cos (2 * y) - 1 < -1 := by
  rw [coeff_eq]
  nlinarith [neg_half_lt_cos_two_mul hy, cos_two_mul_lt_one h0 hy]

variable {L : ℝ → ℝ}

/-- A function given by the root `c - √(c² - 1)` is continuous. -/
theorem continuous_of_eq
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1)) :
    Continuous L := by
  rw [funext hL]
  fun_prop

/-- At `y = π/6`, where `c = -2`, the root `c - √(c² - 1)` is `-2 - √3`. -/
theorem apply_pi_div_six
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1)) :
    L (π / 6) = -2 - √3 := by
  have h4 : cos (4 * (π / 6)) = -(1 / 2) := by
    rw [show 4 * (π / 6) = 2 * π / 3 by ring]
    exact cos_two_pi_div_three
  have h2 : cos (2 * (π / 6)) = 1 / 2 := by
    rw [show 2 * (π / 6) = π / 3 by ring]
    exact Real.cos_pi_div_three
  rw [hL, h4, h2]
  norm_num

/-- The root `c - √(c² - 1)` is at most `-1` for `|y| ≤ π/3`. -/
theorem le_neg_one
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {y : ℝ} (hy : |y| ≤ π / 3) : L y ≤ -1 := by
  rw [hL]
  linarith [coeff_le_neg_one hy, Real.sqrt_nonneg ((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1)]

/-- The root `c - √(c² - 1)` is smaller than `-1` for `0 < |y| < π/3`. -/
theorem lt_neg_one
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {y : ℝ} (h0 : y ≠ 0) (hy : |y| < π / 3) : L y < -1 := by
  rw [hL]
  linarith [coeff_lt_neg_one h0 hy,
    Real.sqrt_nonneg ((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1)]

/-- The root `l = c - √(c² - 1)` satisfies `l + l⁻¹ = 2c` for `|y| ≤ π/3`. -/
theorem add_inv
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {y : ℝ} (hy : |y| ≤ π / 3) : L y + (L y)⁻¹ = 2 * (cos (4 * y) - cos (2 * y) - 1) := by
  have hc := coeff_le_neg_one hy
  rw [hL]
  generalize cos (4 * y) - cos (2 * y) - 1 = c at hc ⊢
  have hs : √(c ^ 2 - 1) ^ 2 = c ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs0 := Real.sqrt_nonneg (c ^ 2 - 1)
  generalize √(c ^ 2 - 1) = s at hs hs0 ⊢
  have hne : c - s ≠ 0 := by
    intro h
    linarith
  field_simp
  linear_combination hs

/-- For `|y| ≤ π/3`, `log |l| = arcosh (1 + cos 2y - cos 4y)` for the root `l = c - √(c² - 1)`. -/
theorem log_abs_eq_arcosh
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {y : ℝ} (hy : |y| ≤ π / 3) :
    log |L y| = arcosh (1 + cos (2 * y) - cos (4 * y)) := by
  have h := le_neg_one hL hy
  rw [abs_of_neg (by linarith), hL, arcosh]
  congr 1
  have h2 : (1 + cos (2 * y) - cos (4 * y)) ^ 2 = (cos (4 * y) - cos (2 * y) - 1) ^ 2 := by ring
  rw [h2]
  ring

/-- The logarithm of `|l|` is positive for `0 < |y| < π/3`. -/
theorem log_abs_pos
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {y : ℝ} (h0 : y ≠ 0) (hy : |y| < π / 3) : 0 < log |L y| := by
  have h := lt_neg_one hL h0 hy
  apply Real.log_pos
  rw [abs_of_neg (by linarith)]
  linarith

/-- The function `t ↦ log |L t|` is continuous at the points with `|y| ≤ π/3`. -/
theorem continuousAt_log_abs
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {y : ℝ} (hy : |y| ≤ π / 3) : ContinuousAt (fun t => log |L t|) y := by
  have h := le_neg_one hL hy
  refine ContinuousAt.log (continuous_of_eq hL).abs.continuousAt ?_
  rw [abs_of_neg (by linarith)]
  linarith

/-- The function `t ↦ log |L t|` is integrable on the intervals inside `[-π/3, π/3]`. -/
theorem intervalIntegrable_log_abs
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {a b : ℝ} (ha : |a| ≤ π / 3) (hb : |b| ≤ π / 3) :
    IntervalIntegrable (fun t => log |L t|) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  have hab : Set.uIcc a b ⊆ Set.Icc (-(π / 3)) (π / 3) :=
    Set.uIcc_subset_Icc (abs_le.1 ha) (abs_le.1 hb)
  exact (continuousAt_log_abs hL (abs_le.2 (hab ht))).continuousWithinAt

/-- The derivative of `y ↦ A - k ∫_0^y log |L t| dt` at a point with `|y| < π/3` is
`-(k log |L y|)`. -/
theorem hasDerivAt_sub_mul_integral
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    (A k : ℝ) {y : ℝ} (hy : |y| < π / 3) :
    HasDerivAt (fun u => A - k * ∫ t in (0 : ℝ)..u, log |L t|) (-(k * log |L y|)) y := by
  have hmeas : Measurable fun t : ℝ => log |L t| :=
    Real.measurable_log.comp (continuous_of_eq hL).abs.measurable
  have hint : IntervalIntegrable (fun t => log |L t|) volume 0 y :=
    intervalIntegrable_log_abs hL (by simpa using (div_pos Real.pi_pos three_pos).le) hy.le
  have h := integral_hasDerivAt_right hint
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_log_abs hL hy.le)
  exact ((hasDerivAt_const y A).sub (h.const_mul k)).congr_deriv (by ring)

/-- The integral of `log |L t|` over an interval `[a, b]` with `0 ≤ a < b ≤ π/3` is positive. -/
theorem integral_log_abs_pos
    (hL : ∀ t, L t = cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π / 3) :
    0 < ∫ t in a..b, log |L t| := by
  have hpi := div_pos Real.pi_pos three_pos
  apply intervalIntegral_pos_of_pos_on
    (intervalIntegrable_log_abs hL (by rw [abs_of_nonneg ha]; linarith)
      (by rw [abs_of_nonneg (ha.trans hab.le)]; exact hb)) _ hab
  intro t ht
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  exact log_abs_pos hL ht0.ne' (by rw [abs_of_pos ht0]; linarith [ht.2])

/-! ### The complex root -/

/-- The principal square root of a real number `x`, as a complex number: `√x` for `x ≥ 0` and
`i √(-x)` for `x ≤ 0`. -/
theorem sqrt_ofReal (x : ℝ) :
    Complex.sqrt (x : ℂ) = ((√x : ℝ) : ℂ) + ((√(-x) : ℝ) : ℂ) * Complex.I := by
  rcases le_total 0 x with h | h
  · have h0 : (0 : ℂ) ≤ (x : ℂ) := Complex.zero_le_real.2 h
    rw [Complex.sqrt_of_nonneg h0, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h)]
    simp
  · have h0 : (0 : ℂ) ≤ ((-x : ℝ) : ℂ) := Complex.zero_le_real.2 (neg_nonneg.2 h)
    have e : (x : ℂ) = -((-x : ℝ) : ℂ) := by push_cast; ring
    have hx : √x = 0 := Real.sqrt_eq_zero_of_nonpos h
    rw [hx, e, Complex.sqrt_neg_of_nonneg h0, Complex.sqrt_of_nonneg h0, Complex.ofReal_re]
    simp [mul_comm]

/-- The square of the principal square root. -/
theorem sqrt_mul_self (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
  have h := Complex.cpow_nat_inv_pow z two_ne_zero
  rw [Complex.sqrt, ← sq]
  exact_mod_cast h

variable {Z : ℝ → ℂ}

/-- The complex root `c - √(c² - 1)` in terms of real square roots. -/
theorem complex_eq
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (t : ℝ) :
    Z t = ((cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1) : ℝ) : ℂ) -
      ((√(1 - (cos (4 * t) - cos (2 * t) - 1) ^ 2) : ℝ) : ℂ) * Complex.I := by
  rw [hZ, sqrt_ofReal, neg_sub]
  push_cast
  ring

/-- The complex root `c - √(c² - 1)` is a continuous function of `y`. -/
theorem continuous_complex
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) : Continuous Z := by
  rw [funext (complex_eq hZ)]
  fun_prop

/-- The complex root `l = c - √(c² - 1)` satisfies `l * (2c - l) = 1`. -/
theorem complex_mul
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (y : ℝ) :
    Z y * (2 * ((cos (4 * y) - cos (2 * y) - 1 : ℝ) : ℂ) - Z y) = 1 := by
  have h := sqrt_mul_self (((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1 : ℝ) : ℂ)
  rw [hZ]
  push_cast at h ⊢
  linear_combination -h

/-- The complex root `c - √(c² - 1)` does not vanish. -/
theorem complex_ne_zero
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (y : ℝ) : Z y ≠ 0 := by
  intro h
  have := complex_mul hZ y
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- The complex root `l = c - √(c² - 1)` satisfies `l + l⁻¹ = 2c`, for every real `y`. -/
theorem complex_add_inv
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (y : ℝ) :
    Z y + (Z y)⁻¹ = 2 * ((cos (4 * y) - cos (2 * y) - 1 : ℝ) : ℂ) := by
  rw [inv_eq_of_mul_eq_one_right (complex_mul hZ y)]
  ring

/-- For `|y| ≤ π/3` the complex root is the real number `c - √(c² - 1)`. -/
theorem complex_eq_ofReal
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (hy : |y| ≤ π / 3) :
    Z y = ((cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1) : ℝ) : ℂ) := by
  have hc := coeff_le_neg_one hy
  have h0 : √(1 - (cos (4 * y) - cos (2 * y) - 1) ^ 2) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  rw [complex_eq hZ, h0]
  simp

/-- For `|y| ≤ π/3` the modulus of the complex root is `|c - √(c² - 1)|`. -/
theorem norm_eq_abs
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (hy : |y| ≤ π / 3) :
    ‖Z y‖ = |cos (4 * y) - cos (2 * y) - 1 - √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1)| := by
  rw [complex_eq_ofReal hZ hy, Complex.norm_real, Real.norm_eq_abs]

/-- For `π/3 ≤ y ≤ 2π/3` the coefficient `c = cos 4y - cos 2y - 1` has `c² ≤ 1`. -/
theorem coeff_sq_le_one {y : ℝ} (h1 : π / 3 ≤ y) (h2 : y ≤ 2 * π / 3) :
    (cos (4 * y) - cos (2 * y) - 1) ^ 2 ≤ 1 := by
  have hx : cos (2 * y) ≤ -(1 / 2) := by
    rcases le_total (2 * y) π with h | h
    · rw [← cos_two_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h (by linarith)
    · rw [← Real.cos_two_pi_sub (2 * y), ← cos_two_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hx1 := Real.neg_one_le_cos (2 * y)
  rw [coeff_eq]
  have ha : -1 ≤ 2 * cos (2 * y) ^ 2 - cos (2 * y) - 2 := by nlinarith
  have hb : 2 * cos (2 * y) ^ 2 - cos (2 * y) - 2 ≤ 1 := by nlinarith
  nlinarith

/-- Where `c² ≤ 1` the complex root `c - √(c² - 1)` has modulus `1`. -/
theorem norm_eq_one_of_sq_le
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (h : (cos (4 * y) - cos (2 * y) - 1) ^ 2 ≤ 1) : ‖Z y‖ = 1 := by
  have h0 : √((cos (4 * y) - cos (2 * y) - 1) ^ 2 - 1) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by linarith)
  rw [complex_eq hZ, h0, sub_zero]
  generalize cos (4 * y) - cos (2 * y) - 1 = c at h ⊢
  have hs : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have e : (c : ℂ) - ((√(1 - c ^ 2) : ℝ) : ℂ) * Complex.I =
      ((c : ℝ) : ℂ) + ((-√(1 - c ^ 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.norm_add_mul_I, Real.sqrt_eq_one]
  nlinarith

/-- For `π/3 ≤ y ≤ 2π/3` the complex root has modulus `1`. -/
theorem norm_eq_one
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (h1 : π / 3 ≤ y) (h2 : y ≤ 2 * π / 3) : ‖Z y‖ = 1 :=
  norm_eq_one_of_sq_le hZ (coeff_sq_le_one h1 h2)

/-- The function `t ↦ log |l|` for the complex root `l = c - √(c² - 1)` is continuous. -/
theorem continuous_log_norm
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) :
    Continuous fun t => log ‖Z t‖ :=
  (continuous_complex hZ).norm.log fun t => norm_ne_zero_iff.2 (complex_ne_zero hZ t)

/-- The derivative of `y ↦ A - k ∫_0^y log |l| dt` for the complex root `l = c - √(c² - 1)` is
`-(k log |l|)`, at every real `y`. -/
theorem hasDerivAt_sub_mul_integral_log_norm
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (A k y : ℝ) :
    HasDerivAt (fun u => A - k * ∫ t in (0 : ℝ)..u, log ‖Z t‖) (-(k * log ‖Z y‖)) y := by
  have hc := continuous_log_norm hZ
  have h := integral_hasDerivAt_right (hc.intervalIntegrable 0 y)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact ((hasDerivAt_const y A).sub (h.const_mul k)).congr_deriv (by ring)

/-- For `|y| ≤ π/3`, `log |l| = arcosh (1 + cos 2y - cos 4y)` for the complex root
`l = c - √(c² - 1)`. -/
theorem log_norm_eq_arcosh
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (hy : |y| ≤ π / 3) :
    log ‖Z y‖ = arcosh (1 + cos (2 * y) - cos (4 * y)) := by
  rw [norm_eq_abs hZ hy]
  exact log_abs_eq_arcosh
    (L := fun t => cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    (fun _ => rfl) hy

/-- The logarithm of `|l|` is positive for `0 < |y| < π/3`, for the complex root
`l = c - √(c² - 1)`. -/
theorem log_norm_pos
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {y : ℝ} (h0 : y ≠ 0) (hy : |y| < π / 3) : 0 < log ‖Z y‖ := by
  rw [norm_eq_abs hZ hy.le]
  exact log_abs_pos
    (L := fun t => cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    (fun _ => rfl) h0 hy

/-- The integral of `log |l|` over an interval `[a, b]` with `0 ≤ a < b ≤ π/3` is positive. -/
theorem integral_log_norm_pos
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ π / 3) :
    0 < ∫ t in a..b, log ‖Z t‖ := by
  apply intervalIntegral_pos_of_pos_on ((continuous_log_norm hZ).intervalIntegrable a b) _ hab
  intro t ht
  have ht0 : 0 < t := lt_of_le_of_lt ha ht.1
  exact log_norm_pos hZ ht0.ne' (by rw [abs_of_pos ht0]; linarith [ht.2])

/-- The integral of `log |l|` over an interval inside `[π/3, 2π/3]` vanishes: there `|l| = 1`. -/
theorem integral_log_norm_eq_zero
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ))
    {a b : ℝ} (ha : π / 3 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * π / 3) :
    ∫ t in a..b, log ‖Z t‖ = 0 := by
  have h : ∀ t ∈ Set.uIcc a b, log ‖Z t‖ = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    rw [norm_eq_one hZ (ha.trans ht.1) (ht.2.trans hb), Real.log_one]
  rw [integral_congr h, intervalIntegral.integral_zero]

/-- At `y = 0`, where `c = -1`, the complex root `c - √(c² - 1)` is `-1`. -/
theorem complex_apply_zero
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) : Z 0 = -1 := by
  rw [hZ]
  simp

/-- At `y = π/6`, where `c = -2`, the complex root `c - √(c² - 1)` is `-2 - √3`. -/
theorem complex_apply_pi_div_six
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) :
    Z (π / 6) = ((-2 - √3 : ℝ) : ℂ) := by
  have hpi : |π / 6| ≤ π / 3 := by
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  rw [complex_eq_ofReal hZ hpi]
  exact congrArg _ (apply_pi_div_six
    (L := fun t => cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
    fun _ => rfl)

/-- At `y = π/2`, where `c = 1`, the complex root `c - √(c² - 1)` is `1`. -/
theorem complex_apply_pi_div_two
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) : Z (π / 2) = 1 := by
  have h4 : cos (4 * (π / 2)) = 1 := by
    rw [show 4 * (π / 2) = 2 * π by ring, Real.cos_two_pi]
  have h2 : cos (2 * (π / 2)) = -1 := by
    rw [show 2 * (π / 2) = π by ring, Real.cos_pi]
  rw [hZ, h4, h2]
  norm_num

/-- The complex root `l = c - √(c² - 1)` is an even function of `y`. -/
theorem complex_neg
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (y : ℝ) :
    Z (-y) = Z y := by
  rw [hZ, hZ, mul_neg, mul_neg, cos_neg, cos_neg]

/-- The derivative of `y ↦ A - k ∫_0^{|y|} log |l| dt` for the complex root `l = c - √(c² - 1)`
is `-(k log |l|)` at every `y > 0`. -/
theorem hasDerivAt_sub_mul_integral_abs_log_norm_of_pos
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (A k : ℝ) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (fun u => A - k * ∫ t in (0 : ℝ)..|u|, log ‖Z t‖) (-(k * log ‖Z y‖)) y := by
  refine (hasDerivAt_sub_mul_integral_log_norm hZ A k y).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hy] with u hu
  rw [abs_of_pos hu]

/-- The derivative of `y ↦ A - k ∫_0^{|y|} log |l| dt` for the complex root `l = c - √(c² - 1)`
is `k log |l|` at every `y < 0`. -/
theorem hasDerivAt_sub_mul_integral_abs_log_norm_of_neg
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (A k : ℝ) {y : ℝ}
    (hy : y < 0) :
    HasDerivAt (fun u => A - k * ∫ t in (0 : ℝ)..|u|, log ‖Z t‖) (k * log ‖Z y‖) y := by
  have h := (hasDerivAt_sub_mul_integral_log_norm hZ A k (-y)).scomp y (hasDerivAt_neg y)
  rw [complex_neg hZ] at h
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hy] with u hu
  simp [abs_of_neg hu]

/-- The derivative of `y ↦ A - k ∫_0^{|y|} log |l| dt` for the complex root `l = c - √(c² - 1)`
vanishes at `y = 0`, where `|l| = 1`. -/
theorem hasDerivAt_sub_mul_integral_abs_log_norm_zero
    (hZ : ∀ t, Z t = ((cos (4 * t) - cos (2 * t) - 1 : ℝ) : ℂ) -
      Complex.sqrt (((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1 : ℝ) : ℂ)) (A k : ℝ) :
    HasDerivAt (fun u => A - k * ∫ t in (0 : ℝ)..|u|, log ‖Z t‖) 0 0 := by
  have h := hasDerivAt_sub_mul_integral_log_norm hZ A k 0
  rw [complex_apply_zero hZ, norm_neg, norm_one, Real.log_one, mul_zero, neg_zero] at h
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  have habs : Filter.Tendsto (fun u : ℝ => |u|) (nhds 0) (nhds 0) := by
    simpa using (continuous_abs.tendsto (0 : ℝ))
  have h2 := h.comp_tendsto habs
  simp only [Function.comp_def, smul_zero, sub_zero, abs_zero] at h2 ⊢
  exact h2.trans_isBigO (Asymptotics.isBigO_of_le _ fun u => by simp)

end FigureEightLongitude

end Hyperbolic
