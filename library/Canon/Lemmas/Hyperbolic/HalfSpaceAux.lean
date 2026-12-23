import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Coordinate computations behind the upper half-space model

Auxiliary lemmas, stated for bare coordinates `(z, t) : ℂ × ℝ`, which the definition of
`Hyperbolic.UpperHalfSpace` uses to discharge its proof obligations:

* `Hyperbolic.HalfSpaceAux.arsinh_triangle`: the triangle inequality of the hyperbolic distance,
  deduced from Ptolemy's inequality in the Euclidean space `ℂ × ℝ`;
* `Hyperbolic.HalfSpaceAux.herm`: the positive Hermitian matrix of determinant one attached to a
  point, which turns the Poincaré extension of a matrix `g` into the congruence `X ↦ g X gᴴ`
  (`herm_smul`); this gives the action laws and the invariance of the distance;
* `Hyperbolic.HalfSpaceAux.rawDist_vertical`, `rawDist_semicircle`, `tendsto_rawDist_div`:
  vertical lines and the unit semicircle are geodesics, and the distance is infinitesimally the
  Euclidean distance divided by the height;
* `Hyperbolic.HalfSpaceAux.lintegral_Ici_one_div_pow`, `lintegral_Icc_one_div_pow`,
  `comap_withDensity_prod`: the mass of a product set for a measure on `ℂ × ℝ` with a density in
  the height, pulled back to the open upper half-space `{p : ℂ × ℝ // 0 < p.2}`;
* `Hyperbolic.HalfSpaceAux.map_smul_withDensity`, `map_add_withDensity`,
  `comap_withDensity_image_smul`, `comap_withDensity_image_add`: the measure `dx dy dt / t³` is
  invariant under the homotheties `(z, t) ↦ (r z, r t)` and the horizontal translations
  `(z, t) ↦ (z + b, t)`.
-/

open Complex Matrix ComplexConjugate Real Filter Topology MeasureTheory Set ENNReal

noncomputable section

namespace Hyperbolic.HalfSpaceAux

/-! ### The triangle inequality -/

/-- The Euclidean distance between the points `(z, t)` and `(w, s)` of `ℂ × ℝ`. -/
def eucl (z : ℂ) (t : ℝ) (w : ℂ) (s : ℝ) : ℝ := √(Complex.normSq (z - w) + (t - s) ^ 2)

/-- `eucl` is the distance of the `L²` product `ℂ × ℝ`. -/
theorem eucl_eq_dist (z : ℂ) (t : ℝ) (w : ℂ) (s : ℝ) :
    eucl z t w s = dist (WithLp.toLp 2 (z, t)) (WithLp.toLp 2 (w, s)) := by
  rw [WithLp.prod_dist_eq_of_L2, eucl]
  congr 1
  simp [Complex.dist_eq, Complex.sq_norm, Real.dist_eq, sq_abs]

/-- Ptolemy's inequality in `ℂ × ℝ`. -/
theorem eucl_ptolemy (z₁ : ℂ) (t₁ : ℝ) (z₂ : ℂ) (t₂ : ℝ) (z₃ : ℂ) (t₃ : ℝ) (z₄ : ℂ) (t₄ : ℝ) :
    eucl z₁ t₁ z₃ t₃ * eucl z₂ t₂ z₄ t₄ ≤
      eucl z₁ t₁ z₂ t₂ * eucl z₃ t₃ z₄ t₄ + eucl z₂ t₂ z₃ t₃ * eucl z₁ t₁ z₄ t₄ := by
  simp only [eucl_eq_dist]
  exact EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist _ _ _ _

/-- The Euclidean distance from a point to its mirror image in the plane `t = 0`. -/
theorem eucl_self_neg (z : ℂ) {t : ℝ} (ht : 0 < t) : eucl z t z (-t) = 2 * t := by
  rw [eucl]
  have : Complex.normSq (z - z) + (t - -t) ^ 2 = (2 * t) ^ 2 := by simp; ring
  rw [this, Real.sqrt_sq (by positivity)]

/-- The hyperbolic cosine of half the distance is the normalised Euclidean distance to the mirror
image of the second point. -/
theorem cosh_arsinh_eucl (z : ℂ) {t : ℝ} (w : ℂ) {s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    √(1 + (eucl z t w s / (2 * √(t * s))) ^ 2) = eucl z t w (-s) / (2 * √(t * s)) := by
  have hts : 0 < t * s := mul_pos ht hs
  rw [div_pow, mul_pow, Real.sq_sqrt hts.le, eucl, eucl,
    Real.sq_sqrt (by positivity [Complex.normSq_nonneg (z - w)])]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * √(t * s)), ← Real.sqrt_div' _ (by positivity)]
  congr 1
  rw [mul_pow, Real.sq_sqrt hts.le]
  field_simp
  ring

/-- The triangle inequality for the hyperbolic distance of the upper half-space, in coordinates. -/
theorem arsinh_triangle (z₁ z₂ z₃ : ℂ) {t₁ t₂ t₃ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (h₃ : 0 < t₃) :
    2 * arsinh (√(Complex.normSq (z₁ - z₃) + (t₁ - t₃) ^ 2) / (2 * √(t₁ * t₃))) ≤
      2 * arsinh (√(Complex.normSq (z₁ - z₂) + (t₁ - t₂) ^ 2) / (2 * √(t₁ * t₂))) +
        2 * arsinh (√(Complex.normSq (z₂ - z₃) + (t₂ - t₃) ^ 2) / (2 * √(t₂ * t₃))) := by
  change 2 * arsinh (eucl z₁ t₁ z₃ t₃ / (2 * √(t₁ * t₃))) ≤
      2 * arsinh (eucl z₁ t₁ z₂ t₂ / (2 * √(t₁ * t₂))) +
        2 * arsinh (eucl z₂ t₂ z₃ t₃ / (2 * √(t₂ * t₃)))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_add, Real.sinh_arsinh, Real.sinh_arsinh,
    Real.cosh_arsinh, Real.cosh_arsinh, cosh_arsinh_eucl z₁ z₂ h₁ h₂, cosh_arsinh_eucl z₂ z₃ h₂ h₃]
  have hP := eucl_ptolemy z₁ t₁ z₂ t₂ z₃ t₃ z₂ (-t₂)
  rw [eucl_self_neg z₂ h₂] at hP
  have hsymm : eucl z₃ t₃ z₂ (-t₂) = eucl z₂ t₂ z₃ (-t₃) := by
    rw [eucl, eucl, ← Complex.normSq_neg (z₃ - z₂)]
    congr 2 <;> ring_nf
  rw [hsymm] at hP
  have e12 : √(t₁ * t₂) = √t₁ * √t₂ := Real.sqrt_mul h₁.le _
  have e23 : √(t₂ * t₃) = √t₂ * √t₃ := Real.sqrt_mul h₂.le _
  have e13 : √(t₁ * t₃) = √t₁ * √t₃ := Real.sqrt_mul h₁.le _
  have r1 : 0 < √t₁ := Real.sqrt_pos.mpr h₁
  have r2 : 0 < √t₂ := Real.sqrt_pos.mpr h₂
  have r3 : 0 < √t₃ := Real.sqrt_pos.mpr h₃
  have q2 : √t₂ * √t₂ = t₂ := Real.mul_self_sqrt h₂.le
  rw [e12, e23, e13]
  have key : eucl z₁ t₁ z₃ t₃ / (2 * (√t₁ * √t₃)) =
      eucl z₁ t₁ z₃ t₃ * (2 * t₂) / ((2 * (√t₁ * √t₂)) * (2 * (√t₂ * √t₃))) := by
    have h2 : (2 * t₂) = 2 * (√t₂ * √t₂) := by rw [q2]
    rw [h2]; field_simp
  rw [key, div_mul_div_comm, div_mul_div_comm, ← add_div]
  gcongr
  linarith

/-- The hyperbolic distance from a point to itself vanishes, in coordinates. -/
theorem arsinh_self (z : ℂ) (t : ℝ) :
    2 * arsinh (√(Complex.normSq (z - z) + (t - t) ^ 2) / (2 * √(t * t))) = 0 := by
  simp

/-- The hyperbolic distance is symmetric, in coordinates. -/
theorem arsinh_comm (z w : ℂ) (t s : ℝ) :
    2 * arsinh (√(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s))) =
      2 * arsinh (√(Complex.normSq (w - z) + (s - t) ^ 2) / (2 * √(s * t))) := by
  rw [← Complex.normSq_neg (z - w), neg_sub, ← neg_sub t s, neg_sq, mul_comm t s]

/-- Points at hyperbolic distance zero coincide, in coordinates. -/
theorem eq_of_arsinh_eq_zero {z w : ℂ} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (h : 2 * arsinh (√(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s))) = 0) :
    z = w ∧ t = s := by
  have hpos : 0 < 2 * √(t * s) := by
    have := Real.sqrt_pos.mpr (mul_pos ht hs)
    positivity
  have h0 : √(Complex.normSq (z - w) + (t - s) ^ 2) = 0 := by
    have h1 : arsinh (√(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s))) = 0 := by
      simpa using h
    rw [Real.arsinh_eq_zero_iff] at h1
    exact (div_eq_zero_iff.mp h1).resolve_right hpos.ne'
  have hn := Complex.normSq_nonneg (z - w)
  have hs := sq_nonneg (t - s)
  rw [Real.sqrt_eq_zero (by positivity)] at h0
  have hz : Complex.normSq (z - w) = 0 := by linarith
  have ht : (t - s) ^ 2 = 0 := by linarith
  exact ⟨sub_eq_zero.mp (Complex.normSq_eq_zero.mp hz),
    sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ht)⟩

/-! ### Comparison with the Euclidean distance -/

/-- The hyperbolic distance of the upper half-space in coordinates. -/
def rawDist (z : ℂ) (t : ℝ) (w : ℂ) (s : ℝ) : ℝ :=
  2 * arsinh (√(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s)))

/-- The hyperbolic distance is nonnegative, in coordinates. -/
theorem rawDist_nonneg (z : ℂ) (t : ℝ) (w : ℂ) (s : ℝ) : 0 ≤ rawDist z t w s := by
  have : 0 ≤ √(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s)) := by positivity
  exact mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.mpr this)

/-- The hyperbolic sine of half the hyperbolic distance, in coordinates. -/
theorem sinh_half_rawDist (z : ℂ) (t : ℝ) (w : ℂ) (s : ℝ) :
    Real.sinh (rawDist z t w s / 2) = √(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s)) := by
  rw [rawDist, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

/-- The hyperbolic cosine of the hyperbolic distance, in coordinates. -/
theorem cosh_rawDist (z w : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Real.cosh (rawDist z t w s) = 1 + (Complex.normSq (z - w) + (t - s) ^ 2) / (2 * t * s) := by
  have h := Complex.normSq_nonneg (z - w)
  have : rawDist z t w s = 2 * (rawDist z t w s / 2) := by ring
  rw [this, Real.cosh_two_mul, Real.cosh_sq', sinh_half_rawDist, div_pow, Real.sq_sqrt (by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The hyperbolic distance bounds the distance between the logarithms of the heights. -/
theorem abs_log_sub_log_le_rawDist (z w : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    |Real.log t - Real.log s| ≤ rawDist z t w s := by
  rw [← abs_of_nonneg (rawDist_nonneg z t w s), ← Real.cosh_le_cosh, cosh_rawDist z w ht hs,
    ← Real.log_div ht.ne' hs.ne', Real.cosh_log (div_pos ht hs)]
  have h := Complex.normSq_nonneg (z - w)
  have h1 : (t / s + (t / s)⁻¹) / 2 = 1 + (t - s) ^ 2 / (2 * t * s) := by
    field_simp
    ring
  rw [h1]
  gcongr
  linarith

/-- The heights of two points differ at most by the exponential of their hyperbolic distance. -/
theorem le_mul_exp_rawDist (z w : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    t ≤ s * Real.exp (rawDist z t w s) := by
  have h := (abs_le.mp (abs_log_sub_log_le_rawDist z w ht hs)).2
  have h2 : Real.log t ≤ Real.log (s * Real.exp (rawDist z t w s)) := by
    rw [Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff ht (by positivity)).mp h2

/-- The Euclidean distance of two points is bounded in terms of their hyperbolic distance. -/
theorem eucl_le_rawDist (z w : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    √(Complex.normSq (z - w) + (t - s) ^ 2) ≤ s * (Real.exp (rawDist z t w s) - 1) := by
  have hsinh := sinh_half_rawDist z t w s
  have hpos : 0 < 2 * √(t * s) := by
    have := Real.sqrt_pos.mpr (mul_pos ht hs)
    positivity
  rw [eq_div_iff hpos.ne'] at hsinh
  rw [← hsinh]
  have hd := rawDist_nonneg z t w s
  have h1 : √(t * s) ≤ s * Real.exp (rawDist z t w s / 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have := le_mul_exp_rawDist z w ht hs
    calc t * s ≤ (s * Real.exp (rawDist z t w s)) * s := by gcongr
      _ = (s * Real.exp (rawDist z t w s / 2)) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have h2 : 0 ≤ Real.sinh (rawDist z t w s / 2) := Real.sinh_nonneg_iff.mpr (by positivity)
  calc Real.sinh (rawDist z t w s / 2) * (2 * √(t * s))
      ≤ Real.sinh (rawDist z t w s / 2) * (2 * (s * Real.exp (rawDist z t w s / 2))) := by gcongr
    _ = s * (Real.exp (rawDist z t w s) - 1) := by
        rw [Real.sinh_eq]
        have : Real.exp (rawDist z t w s) =
            Real.exp (rawDist z t w s / 2) * Real.exp (rawDist z t w s / 2) := by
          rw [← Real.exp_add]; ring_nf
        have h3 : Real.exp (-(rawDist z t w s / 2)) * Real.exp (rawDist z t w s / 2) = 1 := by
          rw [← Real.exp_add]; simp
        rw [this]
        linear_combination (-s) * h3

/-- The distance of two points in `ℂ × ℝ` is bounded in terms of their hyperbolic distance. -/
theorem dist_prod_le_rawDist (z w : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    dist ((z, t) : ℂ × ℝ) (w, s) ≤ s * (Real.exp (rawDist z t w s) - 1) := by
  have h1 := eucl_le_rawDist z w ht hs
  have hz : dist z w ≤ √(Complex.normSq (z - w) + (t - s) ^ 2) := by
    rw [Complex.dist_eq, ← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t - s)])
  have ht' : dist t s ≤ √(Complex.normSq (z - w) + (t - s) ^ 2) := by
    rw [Real.dist_eq, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [Complex.normSq_nonneg (z - w)])
  rw [Prod.dist_eq]
  exact max_le (hz.trans h1) (ht'.trans h1)

/-- The hyperbolic distance tends to zero with the distance in `ℂ × ℝ`: for every `ε > 0` there is
`δ > 0` such that points of positive height within `δ` of `(w, s)` are at hyperbolic distance
less than `ε` from it. -/
theorem dist_prod_lt_of_rawDist_lt (w : ℂ) {s : ℝ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (z : ℂ) (t : ℝ), 0 < t → rawDist z t w s < δ → dist ((z, t) : ℂ × ℝ) (w, s) < ε := by
  refine ⟨Real.log (1 + ε / s), Real.log_pos (by
    have : 0 < ε / s := div_pos hε hs
    linarith), fun z t ht hd => ?_⟩
  have h2 : s * (Real.exp (rawDist z t w s) - 1) < ε := by
    have : Real.exp (rawDist z t w s) < 1 + ε / s := by
      rwa [← Real.lt_log_iff_exp_lt (by positivity)]
    have h3 : Real.exp (rawDist z t w s) - 1 < ε / s := by linarith
    calc s * (Real.exp (rawDist z t w s) - 1) < s * (ε / s) := by gcongr
      _ = ε := by field_simp
  exact lt_of_le_of_lt (dist_prod_le_rawDist z w ht hs) h2

/-- The hyperbolic distance is continuous in the coordinates, on the open half-space. -/
theorem continuous_rawDist :
    Continuous fun x : {q : ℂ × ℝ // 0 < q.2} × {q : ℂ × ℝ // 0 < q.2} =>
      rawDist x.1.1.1 x.1.1.2 x.2.1.1 x.2.1.2 := by
  have hne : ∀ x : {q : ℂ × ℝ // 0 < q.2} × {q : ℂ × ℝ // 0 < q.2},
      2 * √(x.1.1.2 * x.2.1.2) ≠ 0 := fun x => by
    have := Real.sqrt_pos.mpr (mul_pos x.1.2 x.2.2)
    positivity
  unfold rawDist
  refine continuous_const.mul (Real.continuous_arsinh.comp (Continuous.div ?_ ?_ hne))
  · fun_prop
  · fun_prop

/-- The expression under the inverse hyperbolic sine only depends on the ratio
`(|z - w|² + (t - s)²) / (t s)`. -/
theorem sqrt_div_two_sqrt (A : ℝ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    √A / (2 * √(t * s)) = √(A / (t * s)) / 2 := by
  rw [Real.sqrt_div' _ (mul_pos ht hs).le]
  ring

/-! ### Geodesics and the infinitesimal form of the distance -/

/-- Two nonnegative numbers with the same hyperbolic cosine are equal. -/
theorem eq_of_cosh_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Real.cosh x = Real.cosh y) :
    x = y := by
  have h2 := Real.cosh_le_cosh.mp h.le
  have h3 := Real.cosh_le_cosh.mp h.ge
  rw [abs_of_nonneg hx, abs_of_nonneg hy] at h2 h3
  exact le_antisymm h2 h3

/-- On a vertical line the hyperbolic distance is the difference of the logarithms of the
heights. -/
theorem rawDist_vertical (z : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    rawDist z t z s = |Real.log t - Real.log s| := by
  refine eq_of_cosh_eq (rawDist_nonneg _ _ _ _) (abs_nonneg _) ?_
  rw [cosh_rawDist z z ht hs, Real.cosh_abs, ← Real.log_div ht.ne' hs.ne',
    Real.cosh_log (div_pos ht hs)]
  simp only [sub_self, map_zero, zero_add]
  field_simp
  ring

/-- The unit semicircle over the real axis, parametrised as `s ↦ (tanh s, 1 / cosh s)`, is a
geodesic parametrised by arc length. -/
theorem rawDist_semicircle (s u : ℝ) :
    rawDist (Real.tanh s) (1 / Real.cosh s) (Real.tanh u) (1 / Real.cosh u) = |s - u| := by
  have hs := Real.cosh_pos s
  have hu := Real.cosh_pos u
  refine eq_of_cosh_eq (rawDist_nonneg _ _ _ _) (abs_nonneg _) ?_
  rw [cosh_rawDist _ _ (by positivity) (by positivity), Real.cosh_abs, Real.cosh_sub,
    ← Complex.ofReal_sub, Complex.normSq_ofReal, Real.tanh_eq_sinh_div_cosh,
    Real.tanh_eq_sinh_div_cosh]
  have h1 := Real.cosh_sq s
  have h2 := Real.cosh_sq u
  field_simp
  nlinarith [h1, h2]

/-- The quotient `arsinh x / x` tends to one as `x` tends to zero. -/
theorem tendsto_arsinh_div : Tendsto (fun x : ℝ => Real.arsinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_arsinh 0).tendsto_slope
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
    inv_one] at h
  refine h.congr fun x => ?_
  simp [slope, div_eq_inv_mul]

/-- The hyperbolic distance is infinitesimally the Euclidean distance divided by the height:
the quotient of the hyperbolic by the Euclidean distance from a point `p` tends to `1 / t` at
`p`. -/
theorem tendsto_rawDist_div (p : {q : ℂ × ℝ // 0 < q.2}) :
    Tendsto (fun q : {q : ℂ × ℝ // 0 < q.2} =>
        rawDist p.1.1 p.1.2 q.1.1 q.1.2 /
          √(Complex.normSq (p.1.1 - q.1.1) + (p.1.2 - q.1.2) ^ 2))
      (𝓝[≠] p) (𝓝 (1 / p.1.2)) := by
  have hp := p.2
  set E : {q : ℂ × ℝ // 0 < q.2} → ℝ := fun q =>
    √(Complex.normSq (p.1.1 - q.1.1) + (p.1.2 - q.1.2) ^ 2) with hE
  set S : {q : ℂ × ℝ // 0 < q.2} → ℝ := fun q => √(p.1.2 * q.1.2) with hS
  have hz : Continuous fun q : {q : ℂ × ℝ // 0 < q.2} => q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have ht : Continuous fun q : {q : ℂ × ℝ // 0 < q.2} => q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hEc : Continuous E :=
    Real.continuous_sqrt.comp ((Complex.continuous_normSq.comp (continuous_const.sub hz)).add
      ((continuous_const.sub ht).pow 2))
  have hSc : Continuous S := Real.continuous_sqrt.comp (continuous_const.mul ht)
  have hSpos : ∀ q, 0 < S q := fun q => Real.sqrt_pos.mpr (mul_pos hp q.2)
  have hEp : E p = 0 := by simp [hE]
  have hSp : S p = p.1.2 := by
    simp only [hS]
    rw [← sq, Real.sqrt_sq hp.le]
  have hE0 : ∀ q, q ≠ p → E q ≠ 0 := by
    intro q hq h0
    apply hq
    have h1 : Complex.normSq (p.1.1 - q.1.1) + (p.1.2 - q.1.2) ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.mp h0
      exact le_antisymm this (by positivity [Complex.normSq_nonneg (p.1.1 - q.1.1)])
    have h2 : Complex.normSq (p.1.1 - q.1.1) = 0 := by
      nlinarith [Complex.normSq_nonneg (p.1.1 - q.1.1), sq_nonneg (p.1.2 - q.1.2)]
    have h3 : (p.1.2 - q.1.2) ^ 2 = 0 := by
      nlinarith [Complex.normSq_nonneg (p.1.1 - q.1.1), sq_nonneg (p.1.2 - q.1.2)]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp h2)).symm
    · exact (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)).symm
  -- the argument of `arsinh` tends to zero through nonzero values
  have hx : Tendsto (fun q => E q / (2 * S q)) (𝓝[≠] p) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun q => E q / (2 * S q)) (𝓝 p) (𝓝 (E p / (2 * S p))) :=
        (hEc.div (continuous_const.mul hSc) fun q => (mul_pos two_pos (hSpos q)).ne').tendsto p
      rw [hEp, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have := hSpos q
      exact div_ne_zero (hE0 q hq) (by positivity)
  have h1 := tendsto_arsinh_div.comp hx
  have h2 : Tendsto (fun q => 1 / S q) (𝓝[≠] p) (𝓝 (1 / p.1.2)) := by
    have : Tendsto (fun q => 1 / S q) (𝓝 p) (𝓝 (1 / S p)) :=
      (continuous_const.div hSc fun q => (hSpos q).ne').tendsto p
    rw [hSp] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr fun q => ?_
  have := hSpos q
  simp only [Function.comp_apply, rawDist]
  change Real.arsinh (E q / (2 * S q)) / (E q / (2 * S q)) * (1 / S q) =
    2 * Real.arsinh (E q / (2 * S q)) / E q
  field_simp

/-! ### The Hermitian matrix of a point -/

/-- The Hermitian matrix `t⁻¹ • !![|z|² + t², z; conj z, 1]` of the point `(z, t)`. -/
def herm (z : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Complex.normSq z + t ^ 2 : ℝ) : ℂ) / t, z / t; conj z / t, 1 / t]

/-- A point is determined by its Hermitian matrix. -/
theorem herm_inj {z w : ℂ} {t s : ℝ} (ht : t ≠ 0) (hs : s ≠ 0) (h : herm z t = herm w s) :
    z = w ∧ t = s := by
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp only [herm, of_apply, cons_val', cons_val_one, cons_val_zero, empty_val',
    cons_val_fin_one] at h11 h01
  have hts : t = s := by
    have : ((1 / t : ℝ) : ℂ) = ((1 / s : ℝ) : ℂ) := by push_cast; exact h11
    have := Complex.ofReal_injective this
    field_simp at this
    linarith
  refine ⟨?_, hts⟩
  subst hts
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp at h01
  exact h01

/-- The denominator of the Poincaré extension is positive. -/
theorem den_pos {a b c d : ℂ} (h : a * d - b * c = 1) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    0 < Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2 := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      rintro rfl
      simp [hc] at h
    subst hc
    simp [Complex.normSq_pos.mpr hd]
  · have : 0 < Complex.normSq c * t ^ 2 := mul_pos (Complex.normSq_pos.mpr hc) (by positivity)
    have := Complex.normSq_nonneg (c * z + d)
    linarith

/-- The Poincaré extension of `!![a, b; c, d]` corresponds to the congruence by this matrix on
Hermitian matrices. -/
theorem herm_smul {a b c d : ℂ} (h : a * d - b * c = 1) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    herm (((a * z + b) * conj (c * z + d) + a * conj c * (t : ℂ) ^ 2) /
        ((Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2 : ℝ) : ℂ))
      (t / (Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2)) =
    !![a, b; c, d] * herm z t * (!![a, b; c, d])ᴴ := by
  have hD := den_pos h z ht
  set D : ℝ := Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2 with hDdef
  have hDc : (D : ℂ) = (c * z + d) * conj (c * z + d) + c * conj c * (t : ℂ) ^ 2 := by
    rw [hDdef]; push_cast; rw [Complex.mul_conj, Complex.mul_conj]
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hc : conj a * conj d - conj b * conj c = 1 := by
    have := congrArg conj h
    simpa using this
  have hz : ((Complex.normSq z + t ^ 2 : ℝ) : ℂ) = z * conj z + (t : ℂ) ^ 2 := by
    push_cast; rw [Complex.mul_conj]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, hz,
      Complex.star_def]
    have : ((Complex.normSq (((a * z + b) * conj (c * z + d) + a * conj c * (t : ℂ) ^ 2) / (D : ℂ))
        + (t / D) ^ 2 : ℝ) : ℂ) =
        ((a * z + b) * conj (c * z + d) + a * conj c * (t : ℂ) ^ 2) *
          conj ((a * z + b) * conj (c * z + d) + a * conj c * (t : ℂ) ^ 2) / (D : ℂ) ^ 2
          + ((t : ℂ) / D) ^ 2 := by
      push_cast
      rw [Complex.mul_conj, Complex.normSq_div, Complex.normSq_ofReal]
      push_cast
      ring
    rw [this]
    simp only [map_add, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp
    rw [hDc]
    simp only [map_add, map_mul]
    linear_combination (-(t : ℂ) ^ 2) * h - (t : ℂ) ^ 2 * (a * d - b * c) * hc
  · simp only [herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one, hz,
      Complex.star_def]
    push_cast
    field_simp
    simp only [map_add, map_mul]
    ring
  · simp only [herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one, hz,
      Complex.star_def]
    simp only [map_add, map_mul, map_pow, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    field_simp
    ring
  · simp only [herm, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.mk_one, hz,
      Complex.star_def]
    push_cast
    field_simp
    rw [hDc]
    simp only [map_add, map_mul]
    ring

/-- The trace form of two Hermitian matrices of points computes the ratio which determines their
hyperbolic distance. -/
theorem trace_adjugate_herm (z w : ℂ) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (adjugate (herm z t) * herm w s).trace =
      (((Complex.normSq (z - w) + (t - s) ^ 2) / (t * s) + 2 : ℝ) : ℂ) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp only [herm, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, empty_val', cons_val_fin_one]
  push_cast
  rw [← Complex.mul_conj, ← Complex.mul_conj, ← Complex.mul_conj]
  simp only [map_sub]
  field_simp
  ring

/-- The trace form is invariant under the congruence action of matrices of determinant one. -/
theorem trace_adjugate_congr (M X Y : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.det = 1) :
    (adjugate (M * X * Mᴴ) * (M * Y * Mᴴ)).trace = (adjugate X * Y).trace := by
  have h1 : adjugate M * M = 1 := by rw [Matrix.adjugate_mul, hM, one_smul]
  have h2 : Mᴴ * adjugate Mᴴ = 1 := by
    rw [Matrix.mul_adjugate, Matrix.det_conjTranspose, hM, star_one, one_smul]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib]
  calc (adjugate Mᴴ * (adjugate X * adjugate M) * (M * Y * Mᴴ)).trace
      = (adjugate Mᴴ * (adjugate X * (adjugate M * M) * Y * Mᴴ)).trace := by
        simp only [Matrix.mul_assoc]
    _ = (adjugate X * (adjugate M * M) * Y * (Mᴴ * adjugate Mᴴ)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (adjugate X * Y).trace := by rw [h1, h2, Matrix.mul_one, Matrix.mul_one]

/-! ### The Poincaré extension in coordinates -/

/-- The `ℂ`-coordinate of the image of `(z, t)` under the Poincaré extension of
`!![a, b; c, d]`. -/
def mobZ (a b c d : ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  ((a * z + b) * conj (c * z + d) + a * conj c * (t : ℂ) ^ 2) /
    ((Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2 : ℝ) : ℂ)

/-- The height of the image of `(z, t)` under the Poincaré extension of a matrix with second row
`(c, d)`. -/
def mobT (c d : ℂ) (z : ℂ) (t : ℝ) : ℝ :=
  t / (Complex.normSq (c * z + d) + Complex.normSq c * t ^ 2)

/-- The height of the image is positive. -/
theorem mobT_pos {a b c d : ℂ} (h : a * d - b * c = 1) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    0 < mobT c d z t :=
  div_pos ht (den_pos h z ht)

/-- The entries of a matrix of `SL(2, ℂ)` satisfy `a d - b c = 1`. -/
theorem det_entries (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

/-- `herm_smul` for a matrix of `SL(2, ℂ)`. -/
theorem herm_mob (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    herm (mobZ (g 0 0) (g 0 1) (g 1 0) (g 1 1) z t) (mobT (g 1 0) (g 1 1) z t) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * herm z t * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have := herm_smul (det_entries g) z ht
  rw [← Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℂ)] at this
  exact this

/-- The Poincaré extension is compatible with the product of matrices. -/
theorem mob_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    mobZ ((g * h) 0 0) ((g * h) 0 1) ((g * h) 1 0) ((g * h) 1 1) z t =
        mobZ (g 0 0) (g 0 1) (g 1 0) (g 1 1) (mobZ (h 0 0) (h 0 1) (h 1 0) (h 1 1) z t)
          (mobT (h 1 0) (h 1 1) z t) ∧
      mobT ((g * h) 1 0) ((g * h) 1 1) z t =
        mobT (g 1 0) (g 1 1) (mobZ (h 0 0) (h 0 1) (h 1 0) (h 1 1) z t)
          (mobT (h 1 0) (h 1 1) z t) := by
  have ht' := mobT_pos (det_entries h) z ht
  refine herm_inj (mobT_pos (det_entries (g * h)) z ht).ne'
    (mobT_pos (det_entries g) _ ht').ne' ?_
  rw [herm_mob (g * h) z ht, herm_mob g _ ht', herm_mob h z ht,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The Poincaré extension of the identity matrix is the identity. -/
theorem mob_one (z : ℂ) (t : ℝ) :
    mobZ ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) 0 0) ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) 0 1)
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) 1 0) ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) 1 1)
        z t = z ∧
      mobT ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) 1 0)
        ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) 1 1) z t = t := by
  simp [mobZ, mobT]

/-- The Poincaré extension of a matrix of determinant one preserves the ratio
`(|z - w|² + (t - s)²) / (t s)`. -/
theorem mob_ratio {a b c d : ℂ} (h : a * d - b * c = 1) (z w : ℂ) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) :
    (Complex.normSq (mobZ a b c d z t - mobZ a b c d w s) + (mobT c d z t - mobT c d w s) ^ 2) /
        (mobT c d z t * mobT c d w s) =
      (Complex.normSq (z - w) + (t - s) ^ 2) / (t * s) := by
  have e1 := trace_adjugate_herm (mobZ a b c d z t) (mobZ a b c d w s) (mobT_pos h z ht)
    (mobT_pos h w hs)
  have e2 := trace_adjugate_herm z w ht hs
  have hM : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    rw [Matrix.det_fin_two_of]; exact h
  have e3 := trace_adjugate_congr !![a, b; c, d] (herm z t) (herm w s) hM
  rw [← herm_smul h z ht, ← herm_smul h w hs] at e3
  have e4 : (((Complex.normSq (mobZ a b c d z t - mobZ a b c d w s) +
      (mobT c d z t - mobT c d w s) ^ 2) / (mobT c d z t * mobT c d w s) + 2 : ℝ) : ℂ) =
      (((Complex.normSq (z - w) + (t - s) ^ 2) / (t * s) + 2 : ℝ) : ℂ) := by
    rw [← e1, ← e2]; exact e3
  have e5 := Complex.ofReal_injective e4
  linarith

/-- The Poincaré extension of a matrix of determinant one preserves the hyperbolic distance. -/
theorem mob_dist {a b c d : ℂ} (h : a * d - b * c = 1) (z w : ℂ) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) :
    2 * arsinh (√(Complex.normSq (mobZ a b c d z t - mobZ a b c d w s) +
        (mobT c d z t - mobT c d w s) ^ 2) / (2 * √(mobT c d z t * mobT c d w s))) =
      2 * arsinh (√(Complex.normSq (z - w) + (t - s) ^ 2) / (2 * √(t * s))) := by
  rw [sqrt_div_two_sqrt _ (mobT_pos h z ht) (mobT_pos h w hs), sqrt_div_two_sqrt _ ht hs,
    mob_ratio h z w ht hs]

/-! ### Integrals of powers of the height -/

/-- The function `-1 / ((k + 1) t ^ (k + 1))` is a primitive of `1 / t ^ (k + 2)` away from
zero. -/
theorem hasDerivAt_neg_inv_pow (k : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => -(1 / ((k + 1) * t ^ (k + 1)))) (1 / t ^ (k + 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (k + 1)) ((k + 1 : ℕ) * t ^ k) t := by
    simpa using hasDerivAt_pow (k + 1) t
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 := ((h1.const_mul ((k : ℝ) + 1)).fun_inv (by positivity)).fun_neg
  have e : (1 / t ^ (k + 2) : ℝ) =
      -(-((↑k + 1) * (↑(k + 1) * t ^ k)) / ((↑k + 1) * t ^ (k + 1)) ^ 2) := by
    push_cast
    field_simp
    ring
  have h3 : (fun t : ℝ => -(1 / (((k : ℝ) + 1) * t ^ (k + 1)))) =
      fun i => -(((k : ℝ) + 1) * i ^ (k + 1))⁻¹ := by
    funext x
    rw [one_div]
  rw [h3, e]
  exact h2

/-- The integral of `1 / t ^ (k + 2)` over `[a, ∞)` is `1 / ((k + 1) a ^ (k + 1))`. -/
theorem lintegral_Ici_one_div_pow (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Ici a, ENNReal.ofReal (1 / t ^ (k + 2)) =
      ENNReal.ofReal (1 / ((k + 1) * a ^ (k + 1))) := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun t : ℝ => -(1 / ((k + 1) * t ^ (k + 1))))
      (1 / x ^ (k + 2)) x := fun x hx => hasDerivAt_neg_inv_pow k (ha.trans_le hx).ne'
  have hpos : ∀ x ∈ Ioi a, (0 : ℝ) ≤ 1 / x ^ (k + 2) := fun x hx => by
    have : 0 < x := ha.trans hx
    positivity
  have hlim : Tendsto (fun t : ℝ => -(1 / ((k + 1) * t ^ (k + 1)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ((k : ℝ) + 1) * t ^ (k + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by omega))
    have h2 := (tendsto_inv_atTop_zero.comp h1).neg
    simpa [Function.comp_def] using h2
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpos)), hval]
  congr 1
  ring

/-- The integral of `1 / t ^ (k + 2)` over `[a, b]` is
`1 / ((k + 1) a ^ (k + 1)) - 1 / ((k + 1) b ^ (k + 1))`. -/
theorem lintegral_Icc_one_div_pow (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (1 / t ^ (k + 2)) =
      ENNReal.ofReal (1 / ((k + 1) * a ^ (k + 1)) - 1 / ((k + 1) * b ^ (k + 1))) := by
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(1 / ((k + 1) * t ^ (k + 1))))
      (1 / x ^ (k + 2)) x := fun x hx => by
    rw [uIcc_of_le hab] at hx
    exact hasDerivAt_neg_inv_pow k (ha.trans_le hx.1).ne'
  have hcont : ContinuousOn (fun x : ℝ => 1 / x ^ (k + 2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    refine continuousOn_const.div (continuous_pow _).continuousOn fun x hx => ?_
    have : 0 < x := ha.trans_le hx.1
    positivity
  have hint : IntervalIntegrable (fun x : ℝ => 1 / x ^ (k + 2)) volume a b :=
    hcont.intervalIntegrable
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hab] at hval
  have hpos : ∀ x ∈ Ioc a b, (0 : ℝ) ≤ 1 / x ^ (k + 2) := fun x hx => by
    have : 0 < x := ha.trans hx.1
    positivity
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hint)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpos)), hval]
  congr 1
  ring

/-! ### Measures with a density in the height -/

/-- A density that depends only on the height gives a product set the area of its base times the
integral of the density over its heights. -/
theorem withDensity_snd_prod {f : ℝ → ℝ≥0∞} (hf : Measurable f) {A : Set ℂ} {B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((volume : Measure (ℂ × ℝ)).withDensity fun q => f q.2) (A ×ˢ B) =
      volume A * ∫⁻ t in B, f t := by
  rw [withDensity_apply _ (hA.prod hB), Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun q : ℂ × ℝ => f q.2) (hf.comp measurable_snd).aemeasurable]
  simp [mul_comm]

/-- The inclusion of the open upper half-space into `ℂ × ℝ` is a measurable embedding. -/
theorem measurableEmbedding_val :
    MeasurableEmbedding (Subtype.val : {p : ℂ × ℝ // 0 < p.2} → ℂ × ℝ) :=
  MeasurableEmbedding.subtype_coe (measurableSet_lt measurable_const measurable_snd)

/-- The pull-back of a measure on `ℂ × ℝ` to the open upper half-space gives the set of points
with `z ∈ A` and height in `B` the mass of `A ×ˢ B`, if `B` consists of positive numbers. -/
theorem comap_val_prod (μ : Measure (ℂ × ℝ)) {A : Set ℂ} {B : Set ℝ} (hB0 : B ⊆ Ioi 0) :
    (μ.comap fun p : {p : ℂ × ℝ // 0 < p.2} => (p.1.1, p.1.2)) {p | p.1.1 ∈ A ∧ p.1.2 ∈ B} =
      μ (A ×ˢ B) := by
  refine (measurableEmbedding_val.comap_apply _ _).trans (congrArg _ ?_)
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro hq
    exact ⟨⟨q, hB0 hq.2⟩, hq, rfl⟩

/-- The pull-back to the open upper half-space of a measure with a density in the height gives
the set of points with `z ∈ A` and height in `B` the area of `A` times the integral of the density
over `B`, if `B` consists of positive numbers. -/
theorem comap_withDensity_prod {f : ℝ → ℝ≥0∞} (hf : Measurable f) {A : Set ℂ} {B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hB0 : B ⊆ Ioi 0) :
    (((volume : Measure (ℂ × ℝ)).withDensity fun q => f q.2).comap
        fun p : {p : ℂ × ℝ // 0 < p.2} => (p.1.1, p.1.2)) {p | p.1.1 ∈ A ∧ p.1.2 ∈ B} =
      volume A * ∫⁻ t in B, f t := by
  rw [← withDensity_snd_prod hf hA hB]
  exact comap_val_prod _ hB0

/-! ### Invariance of `dx dy dt / t³` -/

/-- Lebesgue measure on `ℂ × ℝ` is a Haar measure. -/
theorem isAddHaarMeasure_volume : (volume : Measure (ℂ × ℝ)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure ℝ)

/-- The measure `dx dy dt / t³` on `ℂ × ℝ` is invariant under the homotheties `q ↦ r • q` with
`r > 0`. -/
theorem map_smul_withDensity {r : ℝ} (hr : 0 < r) :
    Measure.map (fun q : ℂ × ℝ => r • q)
        ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)) =
      (volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3) := by
  have hfin : Module.finrank ℝ (ℂ × ℝ) = 3 := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  have := isAddHaarMeasure_volume
  have hmp : MeasurePreserving (fun q : ℂ × ℝ => r • q) volume
      (ENNReal.ofReal (1 / r ^ 3) • (volume : Measure (ℂ × ℝ))) := by
    refine ⟨measurable_const_smul r, ?_⟩
    rw [Measure.map_addHaar_smul volume hr.ne', hfin, abs_of_pos (by positivity), one_div]
  have hF : Measurable fun q : ℂ × ℝ => ENNReal.ofReal (r ^ 3 / q.2 ^ 3) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3))
  ext s hs
  rw [Measure.map_apply (measurable_const_smul r) hs,
    withDensity_apply _ (measurable_const_smul r hs), withDensity_apply _ hs]
  have h1 := hmp.setLIntegral_comp_preimage hs hF
  have h2 : ∀ q : ℂ × ℝ, ENNReal.ofReal (r ^ 3 / (r • q).2 ^ 3) = ENNReal.ofReal (1 / q.2 ^ 3) := by
    intro q
    congr 1
    rw [Prod.smul_snd, smul_eq_mul, mul_pow]
    field_simp
  simp only [h2] at h1
  rw [h1, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ofReal_ne_top]
  refine lintegral_congr fun q => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The measure `dx dy dt / t³` on `ℂ × ℝ` is invariant under the horizontal translations
`(z, t) ↦ (z + b, t)`. -/
theorem map_add_withDensity (b : ℂ) :
    Measure.map (fun q : ℂ × ℝ => q + (b, 0))
        ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)) =
      (volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3) := by
  have := isAddHaarMeasure_volume
  have hmp := measurePreserving_add_right (volume : Measure (ℂ × ℝ)) ((b, 0) : ℂ × ℝ)
  have hF : Measurable fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_snd.pow_const 3))
  ext s hs
  rw [Measure.map_apply (measurable_add_const _) hs,
    withDensity_apply _ (measurable_add_const _ hs), withDensity_apply _ hs,
    ← hmp.setLIntegral_comp_preimage hs hF]
  simp

/-- A measure that a measurable bijection preserves gives a set and its image the same mass. -/
theorem measure_image_of_map_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (e : α ≃ᵐ α)
    (h : Measure.map e μ = μ) (T : Set α) : μ (e '' T) = μ T := by
  conv_lhs => rw [← h]
  rw [e.map_apply, e.injective.preimage_image]

/-- The pull-back of `dx dy dt / t³` to the open upper half-space is invariant under the
homotheties `(z, t) ↦ (r z, r t)` with `r > 0`. -/
theorem comap_withDensity_image_smul {r : ℝ} (hr : 0 < r) (S : Set {p : ℂ × ℝ // 0 < p.2}) :
    (((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)).comap
        fun p : {p : ℂ × ℝ // 0 < p.2} => (p.1.1, p.1.2))
        ((fun p : {p : ℂ × ℝ // 0 < p.2} =>
          (⟨((r : ℂ) * p.1.1, r * p.1.2), mul_pos hr p.2⟩ : {p : ℂ × ℝ // 0 < p.2})) '' S) =
      (((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)).comap
        fun p : {p : ℂ × ℝ // 0 < p.2} => (p.1.1, p.1.2)) S := by
  refine (measurableEmbedding_val.comap_apply _ _).trans
    (Eq.trans ?_ (measurableEmbedding_val.comap_apply _ _).symm)
  have himg : Subtype.val '' ((fun p : {p : ℂ × ℝ // 0 < p.2} =>
      (⟨((r : ℂ) * p.1.1, r * p.1.2), mul_pos hr p.2⟩ : {p : ℂ × ℝ // 0 < p.2})) '' S) =
      (MeasurableEquiv.smul₀ r hr.ne' : ℂ × ℝ ≃ᵐ ℂ × ℝ) '' (Subtype.val '' S) := by
    rw [image_image, image_image]
    refine image_congr fun p _ => ?_
    simp [Prod.smul_def]
  rw [himg]
  exact measure_image_of_map_eq _ (map_smul_withDensity hr) _

/-- The pull-back of `dx dy dt / t³` to the open upper half-space is invariant under the
horizontal translations `(z, t) ↦ (z + b, t)`. -/
theorem comap_withDensity_image_add (b : ℂ) (S : Set {p : ℂ × ℝ // 0 < p.2}) :
    (((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)).comap
        fun p : {p : ℂ × ℝ // 0 < p.2} => (p.1.1, p.1.2))
        ((fun p : {p : ℂ × ℝ // 0 < p.2} =>
          (⟨(p.1.1 + b, p.1.2), p.2⟩ : {p : ℂ × ℝ // 0 < p.2})) '' S) =
      (((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)).comap
        fun p : {p : ℂ × ℝ // 0 < p.2} => (p.1.1, p.1.2)) S := by
  refine (measurableEmbedding_val.comap_apply _ _).trans
    (Eq.trans ?_ (measurableEmbedding_val.comap_apply _ _).symm)
  have himg : Subtype.val '' ((fun p : {p : ℂ × ℝ // 0 < p.2} =>
      (⟨(p.1.1 + b, p.1.2), p.2⟩ : {p : ℂ × ℝ // 0 < p.2})) '' S) =
      (MeasurableEquiv.addRight ((b, 0) : ℂ × ℝ)) '' (Subtype.val '' S) := by
    rw [image_image, image_image]
    refine image_congr fun p _ => Prod.ext ?_ ?_ <;> simp
  rw [himg]
  exact measure_image_of_map_eq _ (map_add_withDensity b) _

end Hyperbolic.HalfSpaceAux
