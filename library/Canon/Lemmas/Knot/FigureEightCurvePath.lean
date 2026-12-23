/-
A path on the A-polynomial curve of the figure-eight knot: the eigenvalue of the longitude over
the eigenvalue `exp (iyt)` of the meridian.
-/
import Canon.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.FigureEightLongitude
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A path on the A-polynomial curve of the figure-eight knot

The A-polynomial of the figure-eight knot is `(l - 1) (m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴)`.
For a real number `φ` with `|φ| < π/3` the point `(l, m)`, where `m = exp (iφ)` and `l` is the
eigenvalue `Hyperbolic.figureEightVolume.longitude φ` of the longitude, lies on the zero set of
this polynomial; it is the point `(-1, 1)` for `φ = 0`.  In the logarithmic coordinates `u` and
`v`, with `l = exp u` and `m = exp v`, it is the point `(u, v) = (log |l| + πi, iφ)`.  This file
collects what is needed to integrate the 1-form `-log |l| d(arg m) + log |m| d(arg l)` along the
curves `t ↦ (u, v)` over `φ = yt` and over `φ = a + bt`:

* the values of the polynomial and of its two partial derivatives at a point of the plane;
* the point `(l, m)` lies on the zero set, and for `φ ≠ 0` the partial derivative in `l` does not
  vanish there;
* the curves are infinitely differentiable on `[0, 1]`;
* the integral of the 1-form from `0` to `t` is minus the integral of `log |l|` over the values
  of `φ`, which for `φ = yt` is negative for `y > 0` and positive for `y < 0`.
-/

open Real MvPolynomial MeasureTheory intervalIntegral
open scoped ContDiff

namespace Knot.FigureEightCurvePath

open Hyperbolic

/-- The value at the point `(l, m)` of the A-polynomial of the figure-eight knot. -/
theorem aeval_poly (l m : ℂ) :
    aeval ![l, m] ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) : MvPolynomial (Fin 2) ℤ) =
      (l - 1) * (m ^ 4 * l ^ 2 - (m ^ 8 - m ^ 6 - 2 * m ^ 4 - m ^ 2 + 1) * l + m ^ 4) := by
  simp

/-- The value at the point `(l, m)` of the partial derivative in `l` of the A-polynomial of the
figure-eight knot. -/
theorem aeval_pderiv_zero_poly (l m : ℂ) :
    aeval ![l, m] (pderiv 0 ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) : MvPolynomial (Fin 2) ℤ)) =
      (m ^ 4 * l ^ 2 - (m ^ 8 - m ^ 6 - 2 * m ^ 4 - m ^ 2 + 1) * l + m ^ 4) +
        (l - 1) * (2 * m ^ 4 * l - (m ^ 8 - m ^ 6 - 2 * m ^ 4 - m ^ 2 + 1)) := by
  have h2 : pderiv (0 : Fin 2) (2 : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [show (2 : MvPolynomial (Fin 2) ℤ) = C 2 from (map_ofNat C 2).symm]
    exact pderiv_C
  simp [pderiv_X, h2]
  ring

/-- The value at the point `(l, m)` of the partial derivative in `m` of the A-polynomial of the
figure-eight knot. -/
theorem aeval_pderiv_one_poly (l m : ℂ) :
    aeval ![l, m] (pderiv 1 ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) : MvPolynomial (Fin 2) ℤ)) =
      (l - 1) *
        (4 * m ^ 3 * l ^ 2 - (8 * m ^ 7 - 6 * m ^ 5 - 8 * m ^ 3 - 2 * m) * l + 4 * m ^ 3) := by
  have h2 : pderiv (1 : Fin 2) (2 : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [show (2 : MvPolynomial (Fin 2) ℤ) = C 2 from (map_ofNat C 2).symm]
    exact pderiv_C
  simp [pderiv_X, h2]
  left
  ring

/-- The eigenvalue `l` of the longitude over `m = exp (iφ)` satisfies
`m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴ = 0`, for every real `φ`. -/
theorem curve_longitude (φ : ℝ) :
    Complex.exp (φ * Complex.I) ^ 4 * figureEightVolume.longitude φ ^ 2 -
      (Complex.exp (φ * Complex.I) ^ 8 - Complex.exp (φ * Complex.I) ^ 6 -
        2 * Complex.exp (φ * Complex.I) ^ 4 - Complex.exp (φ * Complex.I) ^ 2 + 1) *
        figureEightVolume.longitude φ + Complex.exp (φ * Complex.I) ^ 4 = 0 := by
  have hmul := FigureEightLongitude.complex_mul (Z := figureEightVolume.longitude)
    (fun _ => rfl) φ
  have hm : Complex.exp (φ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h4 : Complex.exp (φ * Complex.I) ^ 4 + (Complex.exp (φ * Complex.I))⁻¹ ^ 4 =
      2 * Complex.cos (4 * φ) := by
    rw [Complex.two_cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  have h2 : Complex.exp (φ * Complex.I) ^ 2 + (Complex.exp (φ * Complex.I))⁻¹ ^ 2 =
      2 * Complex.cos (2 * φ) := by
    rw [Complex.two_cos, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  push_cast at hmul
  generalize Complex.exp (φ * Complex.I) = m at *
  generalize figureEightVolume.longitude φ = l at *
  have h4' : m ^ 8 + 1 = 2 * Complex.cos (4 * φ) * m ^ 4 := by
    field_simp at h4
    linear_combination h4
  have h2' : m ^ 6 + m ^ 2 = 2 * Complex.cos (2 * φ) * m ^ 4 := by
    field_simp at h2
    linear_combination m ^ 2 * h2
  linear_combination (-m ^ 4) * hmul - l * h4' + l * h2'

/-- For `0 ≤ φ < π/3` the eigenvalue of the longitude is a polynomial in `s = sin φ` minus `s`
times the square root of a positive polynomial in `s`. -/
theorem longitude_eq_sin {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < π / 3) :
    figureEightVolume.longitude φ =
      ((-1 - 6 * sin φ ^ 2 + 8 * sin φ ^ 4 -
        sin φ * √((2 + 6 * sin φ ^ 2 - 8 * sin φ ^ 4) * (6 - 8 * sin φ ^ 2)) : ℝ) : ℂ) := by
  have habs : |φ| < π / 3 := by rwa [abs_of_nonneg h0]
  rw [FigureEightLongitude.complex_eq_ofReal (Z := figureEightVolume.longitude) (fun _ => rfl)
    habs.le]
  have hs : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have hc2 : cos (2 * φ) = 1 - 2 * sin φ ^ 2 := by
    rw [cos_two_mul, cos_sq']
    ring
  have hc4 : cos (4 * φ) = 1 - 8 * sin φ ^ 2 + 8 * sin φ ^ 4 := by
    rw [show 4 * φ = 2 * (2 * φ) by ring, cos_two_mul, hc2]
    ring
  have hc : cos (4 * φ) - cos (2 * φ) - 1 = -1 - 6 * sin φ ^ 2 + 8 * sin φ ^ 4 := by
    rw [hc4, hc2]
    ring
  have hsq : (cos (4 * φ) - cos (2 * φ) - 1) ^ 2 - 1 =
      sin φ ^ 2 * ((2 + 6 * sin φ ^ 2 - 8 * sin φ ^ 4) * (6 - 8 * sin φ ^ 2)) := by
    rw [hc]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs, hc]

/-- For `|φ| < π/3` one has `sin φ ^ 2 < 3/4`. -/
theorem sin_sq_lt {φ : ℝ} (h : |φ| < π / 3) : sin φ ^ 2 < 3 / 4 := by
  have h1 := FigureEightLongitude.neg_half_lt_cos_two_mul h
  have hc2 : cos (2 * φ) = 1 - 2 * sin φ ^ 2 := by
    rw [cos_two_mul, cos_sq']
    ring
  linarith

/-- The curve `t ↦ (l, m)` with `m = exp (iyt)` and `l` the eigenvalue of the longitude over it is
infinitely differentiable on `[0, 1]`, for `|y| < π/3`. -/
theorem contDiffOn_path {y : ℝ} (hy : |y| < π / 3) :
    ContDiffOn ℝ ∞ (fun t : ℝ => (figureEightVolume.longitude (y * t),
      Complex.exp (y * t * Complex.I))) (Set.Icc 0 1) := by
  refine ContDiffOn.prodMk ?_ ?_
  · have hcongr : ∀ t ∈ Set.Icc (0 : ℝ) 1, figureEightVolume.longitude (y * t) =
        ((-1 - 6 * sin (|y| * t) ^ 2 + 8 * sin (|y| * t) ^ 4 -
          sin (|y| * t) * √((2 + 6 * sin (|y| * t) ^ 2 - 8 * sin (|y| * t) ^ 4) *
            (6 - 8 * sin (|y| * t) ^ 2)) : ℝ) : ℂ) := by
      intro t ht
      have h0 : 0 ≤ |y| * t := mul_nonneg (abs_nonneg y) ht.1
      have h1 : |y| * t < π / 3 :=
        lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg y) ht.2) hy
      rw [← longitude_eq_sin h0 h1]
      rcases abs_choice y with h | h
      · rw [h]
      · rw [h, neg_mul, FigureEightLongitude.complex_neg (Z := figureEightVolume.longitude)
          (fun _ => rfl)]
    refine ContDiffOn.congr ?_ hcongr
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    have hsin : ContDiff ℝ ∞ (fun t : ℝ => sin (|y| * t)) :=
      contDiff_sin.comp (contDiff_const.mul contDiff_id)
    refine ContDiffOn.sub (by fun_prop) (hsin.contDiffOn.mul ?_)
    refine ContDiffOn.sqrt (by fun_prop) ?_
    intro t ht
    have h1 : |(|y| * t)| < π / 3 := by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg y) ht.1)]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg y) ht.2) hy
    have hs := sin_sq_lt h1
    have hs0 := sq_nonneg (sin (|y| * t))
    have : 0 < (2 + 6 * sin (|y| * t) ^ 2 - 8 * sin (|y| * t) ^ 4) *
        (6 - 8 * sin (|y| * t) ^ 2) := by
      apply mul_pos
      · nlinarith
      · linarith
    exact this.ne'
  · have : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (y * t * Complex.I)) :=
      Complex.contDiff_exp.comp
        ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
    exact this.contDiffOn

/-- For `0 < |φ| < π/3` the eigenvalue of the longitude is a real number smaller than `-1`. -/
theorem exists_longitude_eq {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < π / 3) :
    ∃ r : ℝ, r < -1 ∧ figureEightVolume.longitude φ = (r : ℂ) :=
  ⟨_, FigureEightLongitude.lt_neg_one
      (L := fun t => cos (4 * t) - cos (2 * t) - 1 - √((cos (4 * t) - cos (2 * t) - 1) ^ 2 - 1))
      (fun _ => rfl) h0 h1,
    FigureEightLongitude.complex_eq_ofReal (Z := figureEightVolume.longitude) (fun _ => rfl)
      h1.le⟩

/-- For `0 < |φ| < π/3` the eigenvalue `l` of the longitude has `l ≠ 0`, `l ≠ 1` and `l² ≠ 1`. -/
theorem longitude_ne {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < π / 3) :
    figureEightVolume.longitude φ ≠ 0 ∧ figureEightVolume.longitude φ ≠ 1 ∧
      figureEightVolume.longitude φ ^ 2 ≠ 1 := by
  obtain ⟨r, hr, h⟩ := exists_longitude_eq h0 h1
  rw [h]
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast (by linarith : r ≠ 0)
  · exact_mod_cast (by linarith : r ≠ 1)
  · have : r ^ 2 ≠ 1 := by nlinarith
    exact_mod_cast this

/-- For `0 < y < π/3` and `0 < t ≤ 1` the integral of `log |l|` from `0` to `yt` is positive. -/
theorem integral_log_norm_pos {y t : ℝ} (hy0 : 0 < y) (hy : y < π / 3) (ht0 : 0 < t)
    (ht : t ≤ 1) : 0 < ∫ u in (0 : ℝ)..(y * t), Real.log ‖figureEightVolume.longitude u‖ :=
  FigureEightLongitude.integral_log_norm_pos (Z := figureEightVolume.longitude) (fun _ => rfl)
    le_rfl (mul_pos hy0 ht0) (by nlinarith)

/-- For `-π/3 < y < 0` and `0 < t ≤ 1` the integral of `log |l|` from `0` to `yt` is negative. -/
theorem integral_log_norm_neg {y t : ℝ} (hy0 : y < 0) (hy : -(π / 3) < y) (ht0 : 0 < t)
    (ht : t ≤ 1) : ∫ u in (0 : ℝ)..(y * t), Real.log ‖figureEightVolume.longitude u‖ < 0 := by
  have h := integral_log_norm_pos (y := -y) (t := t) (by linarith) (by linarith) ht0 ht
  have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := -y * t)
    (fun u => Real.log ‖figureEightVolume.longitude u‖)
  simp only [FigureEightLongitude.complex_neg (Z := figureEightVolume.longitude)
    (fun _ => rfl)] at hcomp
  rw [hcomp, neg_zero, neg_mul, neg_neg, intervalIntegral.integral_symm] at h
  linarith

/-- The curve lies on the zero set of the A-polynomial of the figure-eight knot. -/
theorem aeval_poly_path (φ : ℝ) :
    aeval ![figureEightVolume.longitude φ, Complex.exp (φ * Complex.I)]
      ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
          MvPolynomial (Fin 2) ℤ) = 0 := by
  rw [aeval_poly, curve_longitude, mul_zero]

/-- For `0 < |φ| < π/3` the partial derivative in `l` of the A-polynomial of the figure-eight knot
does not vanish at the point of the curve over `m = exp (iφ)`. -/
theorem aeval_pderiv_zero_poly_path_ne_zero {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < π / 3) :
    aeval ![figureEightVolume.longitude φ, Complex.exp (φ * Complex.I)]
      (pderiv 0 ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
          MvPolynomial (Fin 2) ℤ)) ≠ 0 := by
  obtain ⟨-, hl1, hl2⟩ := longitude_ne h0 h1
  have hm : Complex.exp (φ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcurve := curve_longitude φ
  rw [aeval_pderiv_zero_poly, hcurve, zero_add]
  refine mul_ne_zero (sub_ne_zero.2 hl1) fun h => hl2 ?_
  have h4 : Complex.exp (φ * Complex.I) ^ 4 ≠ 0 := pow_ne_zero 4 hm
  apply mul_left_cancel₀ h4
  linear_combination -hcurve + figureEightVolume.longitude φ * h

/-- The point `(-1, 1)` is a singular point of the zero set of the A-polynomial of the
figure-eight knot: the polynomial and its two partial derivatives vanish there. -/
theorem aeval_poly_start :
    aeval ![(-1 : ℂ), 1] ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
          MvPolynomial (Fin 2) ℤ) = 0 ∧
      aeval ![(-1 : ℂ), 1] (pderiv 0 ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
          MvPolynomial (Fin 2) ℤ)) = 0 ∧
      aeval ![(-1 : ℂ), 1] (pderiv 1 ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
          MvPolynomial (Fin 2) ℤ)) = 0 := by
  rw [aeval_poly, aeval_pderiv_zero_poly, aeval_pderiv_one_poly]
  norm_num

/-! ### The curve from a later starting point -/

/-- The curve `t ↦ (l, m)` with `m = exp (i(a + bt))` and `l` the eigenvalue of the longitude over
it is infinitely differentiable on `[0, 1]`, for `0 ≤ a`, `0 ≤ b` and `a + b < π/3`. -/
theorem contDiffOn_path_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < π / 3) :
    ContDiffOn ℝ ∞ (fun t : ℝ => (figureEightVolume.longitude (a + b * t),
      Complex.exp ((a + b * t : ℝ) * Complex.I))) (Set.Icc 0 1) := by
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a + b * t ∧ a + b * t < π / 3 := fun t ht =>
    ⟨add_nonneg ha (mul_nonneg hb ht.1), by nlinarith [ht.2]⟩
  refine ContDiffOn.prodMk ?_ ?_
  · refine ContDiffOn.congr ?_ fun t ht => longitude_eq_sin (hφ t ht).1 (hφ t ht).2
    refine Complex.ofRealCLM.contDiff.comp_contDiffOn ?_
    have hsin : ContDiff ℝ ∞ (fun t : ℝ => sin (a + b * t)) :=
      contDiff_sin.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
    refine ContDiffOn.sub (by fun_prop) (hsin.contDiffOn.mul ?_)
    refine ContDiffOn.sqrt (by fun_prop) ?_
    intro t ht
    have h1 : |a + b * t| < π / 3 := by
      rw [abs_of_nonneg (hφ t ht).1]
      exact (hφ t ht).2
    have hs := sin_sq_lt h1
    have hs0 := sq_nonneg (sin (a + b * t))
    have : 0 < (2 + 6 * sin (a + b * t) ^ 2 - 8 * sin (a + b * t) ^ 4) *
        (6 - 8 * sin (a + b * t) ^ 2) := by
      apply mul_pos
      · nlinarith
      · linarith
    exact this.ne'
  · have : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((a + b * t : ℝ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_const)
    exact this.contDiffOn

/-- For `0 ≤ a`, `0 < b`, `a + b ≤ π/3` and `0 < t ≤ 1` the integral of `log |l|` from `a` to
`a + bt` is positive. -/
theorem integral_log_norm_pos_add {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b ≤ π / 3)
    (ht0 : 0 < t) (ht : t ≤ 1) :
    0 < ∫ u in a..(a + b * t), Real.log ‖figureEightVolume.longitude u‖ :=
  FigureEightLongitude.integral_log_norm_pos (Z := figureEightVolume.longitude) (fun _ => rfl)
    ha (by nlinarith) (by nlinarith)

/-! ### The curve in logarithmic coordinates -/

/-- For `|φ| < π/3` the eigenvalue of the longitude over `m = exp (iφ)` is a real number
`r ≤ -1`. -/
theorem exists_longitude_eq_of_abs_lt {φ : ℝ} (h1 : |φ| < π / 3) :
    ∃ r : ℝ, r ≤ -1 ∧ figureEightVolume.longitude φ = (r : ℂ) := by
  rcases eq_or_ne φ 0 with rfl | h0
  · refine ⟨-1, le_rfl, ?_⟩
    rw [FigureEightLongitude.complex_apply_zero (Z := figureEightVolume.longitude) fun _ => rfl]
    simp
  · obtain ⟨r, hr, h⟩ := exists_longitude_eq h0 h1
    exact ⟨r, hr.le, h⟩

/-- For `|φ| < π/3` the eigenvalue `l` of the longitude over `m = exp (iφ)` is
`exp (log |l| + πi)`: its argument is `π`. -/
theorem exp_log_norm_longitude {φ : ℝ} (h1 : |φ| < π / 3) :
    Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I) =
      figureEightVolume.longitude φ := by
  obtain ⟨r, hr, h⟩ := exists_longitude_eq_of_abs_lt h1
  have hr0 : r < 0 := by linarith
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr0, Complex.exp_add,
    Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  push_cast
  ring

/-- The curve `t ↦ (u, v) = (log |l| + πi, iφ)`, the curve `t ↦ (l, m)` with `m = exp (iφ)` and `l`
the eigenvalue of the longitude over it in logarithmic coordinates, is infinitely differentiable
on a set on which `φ` and `l` are, if `l` does not vanish there. -/
theorem contDiffOn_logPath {φ : ℝ → ℝ} {s : Set ℝ} (hφ : ContDiffOn ℝ ∞ φ s)
    (hl : ContDiffOn ℝ ∞ (fun t : ℝ => figureEightVolume.longitude (φ t)) s)
    (h0 : ∀ t ∈ s, figureEightVolume.longitude (φ t) ≠ 0) :
    ContDiffOn ℝ ∞ (fun t : ℝ =>
      ((Real.log ‖figureEightVolume.longitude (φ t)‖ : ℂ) + π * Complex.I,
        ((φ t : ℝ) : ℂ) * Complex.I)) s := by
  refine ContDiffOn.prodMk (ContDiffOn.add ?_ contDiffOn_const) (ContDiffOn.mul ?_ contDiffOn_const)
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((ContDiffOn.norm ℝ hl h0).log fun t ht => norm_ne_zero_iff.2 (h0 t ht))
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn hφ

/-- The curve in logarithmic coordinates over `m = exp (iyt)`, for `|y| < π/3`, is piecewise
smooth on `[0, 1]`, with the single piece `[0, 1]`. -/
theorem piecewise_logPath {y : ℝ} (hy : |y| < π / 3) :
    ∃ (n : ℕ) (c : Fin (n + 2) → ℝ), StrictMono c ∧ c 0 = 0 ∧ c (Fin.last (n + 1)) = 1 ∧
      ∀ i : Fin (n + 1), ContDiffOn ℝ ∞ (fun t : ℝ =>
        ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
          ((y * t : ℝ) : ℂ) * Complex.I)) (Set.Icc (c i.castSucc) (c i.succ)) := by
  refine ⟨0, ![0, 1], ?_, rfl, rfl, fun i => ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · fin_cases i
    have h : ContDiffOn ℝ ∞ (fun t : ℝ =>
        ((Real.log ‖figureEightVolume.longitude (y * t)‖ : ℂ) + π * Complex.I,
          ((y * t : ℝ) : ℂ) * Complex.I)) (Set.Icc 0 1) := by
      refine contDiffOn_logPath (contDiff_const.mul contDiff_id).contDiffOn
        (contDiffOn_path hy).fst fun t ht => ?_
      obtain ⟨r, hr, h⟩ := exists_longitude_eq_of_abs_lt (φ := y * t) (by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg y, ht.2])
      rw [h]
      exact_mod_cast (by linarith : r ≠ 0)
    simpa using h

/-- The curve in logarithmic coordinates over `m = exp (i(a + bt))`, for `0 ≤ a`, `0 ≤ b` and
`a + b < π/3`, is piecewise smooth on `[0, 1]`, with the single piece `[0, 1]`. -/
theorem piecewise_logPath_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < π / 3) :
    ∃ (n : ℕ) (c : Fin (n + 2) → ℝ), StrictMono c ∧ c 0 = 0 ∧ c (Fin.last (n + 1)) = 1 ∧
      ∀ i : Fin (n + 1), ContDiffOn ℝ ∞ (fun t : ℝ =>
        ((Real.log ‖figureEightVolume.longitude (a + b * t)‖ : ℂ) + π * Complex.I,
          ((a + b * t : ℝ) : ℂ) * Complex.I)) (Set.Icc (c i.castSucc) (c i.succ)) := by
  refine ⟨0, ![0, 1], ?_, rfl, rfl, fun i => ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all
  · fin_cases i
    have h : ContDiffOn ℝ ∞ (fun t : ℝ =>
        ((Real.log ‖figureEightVolume.longitude (a + b * t)‖ : ℂ) + π * Complex.I,
          ((a + b * t : ℝ) : ℂ) * Complex.I)) (Set.Icc 0 1) := by
      refine contDiffOn_logPath (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
        (contDiffOn_path_add ha hb hab).fst fun t ht => ?_
      obtain ⟨r, hr, h⟩ := exists_longitude_eq_of_abs_lt (φ := a + b * t) (by
        rw [abs_of_nonneg (add_nonneg ha (mul_nonneg hb ht.1))]
        nlinarith [ht.2])
      rw [h]
      exact_mod_cast (by linarith : r ≠ 0)
    simpa using h

/-- For `0 < |φ| < π/3` the point `(l, m) = (exp u, exp v)` with `(u, v) = (log |l| + πi, iφ)`, `l`
being the eigenvalue of the longitude over `m = exp (iφ)`, is a zero of every polynomial `A` that
is the A-polynomial of the figure-eight knot or its negative, and the partial derivative of `A`
in `l` does not vanish there. -/
theorem smooth_point_logPath {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < π / 3)
    {A : MvPolynomial (Fin 2) ℤ}
    (hA : A = (X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) ∨
      A = -((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4))) :
    aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
        Complex.exp ((φ : ℂ) * Complex.I)] A = 0 ∧
      (aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
          Complex.exp ((φ : ℂ) * Complex.I)] (pderiv 0 A) ≠ 0 ∨
        aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
          Complex.exp ((φ : ℂ) * Complex.I)] (pderiv 1 A) ≠ 0) := by
  rw [exp_log_norm_longitude h1]
  rcases hA with rfl | rfl
  · exact ⟨aeval_poly_path _, Or.inl (aeval_pderiv_zero_poly_path_ne_zero h0 h1)⟩
  · rw [map_neg, map_neg, map_neg, neg_eq_zero, neg_ne_zero]
    exact ⟨aeval_poly_path _, Or.inl (aeval_pderiv_zero_poly_path_ne_zero h0 h1)⟩

/-- The integral of `-log |l| d(arg m) + log |m| d(arg l)` along the curve in logarithmic
coordinates over `m = exp (i(a + bs))`, from the parameter `0` to the parameter `t`, is minus the
integral of `log |l|` over the values of the argument of `m`, from `a` to `a + bt`.  Here
`log |l| = Re u`, `log |m| = Re v = 0`, `arg l = Im u = π` and `arg m = Im v = a + bs`. -/
theorem integral_logPath_add (a b t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-((Real.log ‖figureEightVolume.longitude (a + b * s)‖ : ℂ) + π * Complex.I).re *
          deriv (fun r : ℝ => (((a + b * r : ℝ) : ℂ) * Complex.I).im) s +
        (((a + b * s : ℝ) : ℂ) * Complex.I).re *
          deriv (fun r : ℝ =>
            ((Real.log ‖figureEightVolume.longitude (a + b * r)‖ : ℂ) + π * Complex.I).im) s)) =
      -(∫ u in a..(a + b * t), Real.log ‖figureEightVolume.longitude u‖) := by
  have h : ∀ s : ℝ,
      (-((Real.log ‖figureEightVolume.longitude (a + b * s)‖ : ℂ) + π * Complex.I).re *
          deriv (fun r : ℝ => (((a + b * r : ℝ) : ℂ) * Complex.I).im) s +
        (((a + b * s : ℝ) : ℂ) * Complex.I).re *
          deriv (fun r : ℝ =>
            ((Real.log ‖figureEightVolume.longitude (a + b * r)‖ : ℂ) + π * Complex.I).im) s) =
      -(b * Real.log ‖figureEightVolume.longitude (a + b * s)‖) := by
    intro s
    have hd : deriv (fun r : ℝ => (((a + b * r : ℝ) : ℂ) * Complex.I).im) s = b := by
      have h' : (fun r : ℝ => (((a + b * r : ℝ) : ℂ) * Complex.I).im) = fun r => a + b * r := by
        funext r
        simp
      rw [h']
      simp
    rw [hd]
    simp
    ring
  simp_rw [h]
  have hsub := intervalIntegral.mul_integral_comp_add_mul (a := 0) (b := t)
    (f := fun u => Real.log ‖figureEightVolume.longitude u‖) b a
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hsub, mul_zero, add_zero]

/-- The integral of `-log |l| d(arg m) + log |m| d(arg l)` along the curve in logarithmic
coordinates over `m = exp (iys)`, from the parameter `0` to the parameter `t`, is minus the
integral of `log |l|` over the values of the argument of `m`, from `0` to `yt`. -/
theorem integral_logPath (y t : ℝ) :
    (∫ s in (0 : ℝ)..t,
      (-((Real.log ‖figureEightVolume.longitude (y * s)‖ : ℂ) + π * Complex.I).re *
          deriv (fun r : ℝ => (((y * r : ℝ) : ℂ) * Complex.I).im) s +
        (((y * s : ℝ) : ℂ) * Complex.I).re *
          deriv (fun r : ℝ =>
            ((Real.log ‖figureEightVolume.longitude (y * r)‖ : ℂ) + π * Complex.I).im) s)) =
      -(∫ u in (0 : ℝ)..(y * t), Real.log ‖figureEightVolume.longitude u‖) := by
  have h := integral_logPath_add 0 y t
  simpa only [zero_add] using h

/-- At a zero of `B` the derivatives of `(l - 1) B` are those of `B`, times `l - 1`. -/
theorem aeval_pderiv_X_sub_one_mul {x : Fin 2 → ℂ} {B : MvPolynomial (Fin 2) ℤ}
    (hB : aeval x B = 0) (i : Fin 2) :
    aeval x (pderiv i ((X 0 - 1) * B)) = (x 0 - 1) * aeval x (pderiv i B) := by
  simp [Derivation.leibniz, hB]

/-- For `0 < |φ| < π/3` the point `(l, m)` over `m = exp (iφ)` is a smooth point of the curve
`B = 0`, where `A = (l - 1) B` is the A-polynomial of the figure-eight knot or its negative: the
curve left by the factor of the abelian representations. -/
theorem smooth_point_geometric_logPath {φ : ℝ} (h0 : φ ≠ 0) (h1 : |φ| < π / 3)
    {A : MvPolynomial (Fin 2) ℤ}
    (hA : A = (X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) ∨
      A = -((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
        (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4))) :
    ∃ B : MvPolynomial (Fin 2) ℤ, A = (X 0 - 1) * B ∧
      aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
          Complex.exp ((φ : ℂ) * Complex.I)] B = 0 ∧
        (aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
            Complex.exp ((φ : ℂ) * Complex.I)] (pderiv 0 B) ≠ 0 ∨
          aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
            Complex.exp ((φ : ℂ) * Complex.I)] (pderiv 1 B) ≠ 0) := by
  obtain ⟨hz, hd⟩ := smooth_point_logPath h0 h1 hA
  have hne : Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I) - 1 ≠ 0 := by
    rw [exp_log_norm_longitude h1]
    exact sub_ne_zero.2 (longitude_ne h0 h1).2.1
  obtain ⟨B, rfl⟩ : ∃ B, A = (X 0 - 1) * B := by
    rcases hA with rfl | rfl
    · exact ⟨_, rfl⟩
    · exact ⟨_, (mul_neg _ _).symm⟩
  have hB : aeval ![Complex.exp ((Real.log ‖figureEightVolume.longitude φ‖ : ℂ) + π * Complex.I),
      Complex.exp ((φ : ℂ) * Complex.I)] B = 0 := by
    rw [map_mul] at hz
    refine (mul_eq_zero.1 hz).resolve_left ?_
    simpa using hne
  simp only [aeval_pderiv_X_sub_one_mul hB, Matrix.cons_val_zero] at hd
  exact ⟨B, rfl, hB, hd.imp right_ne_zero_of_mul right_ne_zero_of_mul⟩

/-- The starting point `(-1, 1)` is a singular point of the curve `B = 0`, where `(l - 1) B` is
the A-polynomial of the figure-eight knot. -/
theorem aeval_pderiv_geometric_start {B : MvPolynomial (Fin 2) ℤ}
    (hB : ((X 0 - 1) * (X 1 ^ 4 * X 0 ^ 2 -
      (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :
        MvPolynomial (Fin 2) ℤ) = (X 0 - 1) * B) (i : Fin 2) :
    aeval ![(-1 : ℂ), 1] (pderiv i B) = 0 := by
  obtain ⟨hz, h4, h5⟩ := aeval_poly_start
  rw [hB] at hz h4 h5
  have hne : aeval ![(-1 : ℂ), 1] (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    simp
    norm_num
  rw [map_mul] at hz
  have hB0 := (mul_eq_zero.1 hz).resolve_left hne
  have h := aeval_pderiv_X_sub_one_mul hB0 i
  fin_cases i
  · exact (mul_eq_zero.1 (h.symm.trans h4)).resolve_left (by norm_num)
  · exact (mul_eq_zero.1 (h.symm.trans h5)).resolve_left (by norm_num)

end Knot.FigureEightCurvePath
