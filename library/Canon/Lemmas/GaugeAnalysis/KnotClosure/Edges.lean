/-
The boundary torus of the exterior of a knot on the edges of the square.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.GlueMap
import Canon.Lemmas.GaugeAnalysis.KnotExterior.Sutures

/-!
# The boundary torus in the square

The boundary point over the parameter `θ` goes to the edge of the square that the ray of `exp (iθ)`
meets: the top for `R₊`, the bottom for `R₋`, the sides, height for height, for the annuli.

## Main results

* `GaugeAnalysis.KnotClosure.squarePoint_one_of_le`: the point of level `1` on a ray.
* `GaugeAnalysis.KnotClosure.im_squarePoint_eq_one_iff`, `GaugeAnalysis.KnotClosure.im_squarePoint_eq_neg_one_iff`:
  the rays that meet the top and the bottom.
* `GaugeAnalysis.KnotClosure.squarePoint_annulusParam`: the rays of the annuli.
-/

open Set Filter Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

variable {q : ℂ}

/-- The radius of level `1` on a ray closer to the first axis. -/
theorem squareRadius_one_of_le (hq : q.re ^ 2 + q.im ^ 2 = 1) (h : q.im ^ 2 ≤ q.re ^ 2) :
    squareRadius 1 q = |q.re|⁻¹ := by
  have ha : 0 < q.re ^ 2 := by nlinarith
  have hs : Real.sqrt (1 - 4 * 1 * (q.re ^ 2 * q.im ^ 2)) = q.re ^ 2 - q.im ^ 2 := by
    rw [← Real.sqrt_sq (sub_nonneg.2 h)]
    congr 1
    linear_combination -(q.re ^ 2 + q.im ^ 2 + 1) * hq
  rw [squareRadius, hs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_inv]
  congr 1
  rw [show 1 + (q.re ^ 2 - q.im ^ 2) = 2 * q.re ^ 2 by linarith]
  field_simp

/-- The radius of level `1` on a ray closer to the second axis. -/
theorem squareRadius_one_of_ge (hq : q.re ^ 2 + q.im ^ 2 = 1) (h : q.re ^ 2 ≤ q.im ^ 2) :
    squareRadius 1 q = |q.im|⁻¹ := by
  have := squareRadius_one_of_le (q := ⟨q.im, q.re⟩) (by simp only; linarith) h
  rw [squareRadius] at this ⊢
  rwa [mul_comm (q.re ^ 2)]

/-- The point of level `1` on a ray that meets a side. -/
theorem squarePoint_one_of_le (hq : q.re ^ 2 + q.im ^ 2 = 1) (h : q.im ^ 2 ≤ q.re ^ 2) :
    squarePoint 1 q = ⟨q.re / |q.re|, q.im / |q.re|⟩ := by
  refine Complex.ext ?_ ?_ <;>
    simp only [re_squarePoint, im_squarePoint, squareRadius_one_of_le hq h, div_eq_inv_mul]

/-- The square of `sin (π / 4)`. -/
theorem sin_pi_div_four_sq : Real.sin (π / 4) ^ 2 = 1 / 2 := by
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The rays that meet the top. -/
theorem im_squarePoint_eq_one_iff (hq : q.re ^ 2 + q.im ^ 2 = 1) :
    (squarePoint 1 q).im = 1 ↔ Real.sin (π / 4) ≤ q.im := by
  have hs : 0 ≤ Real.sin (π / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have hR := squareRadius_pos (q := q) one_pos
  constructor
  · intro h
    obtain ⟨hu, -, -⟩ := squarePoint_mem one_pos le_rfl hq
    rw [im_squarePoint] at h
    rw [re_squarePoint, mul_pow] at hu
    have h0 : 0 < q.im := by by_contra h0; nlinarith
    have h2 : squareRadius 1 q ^ 2 * q.im ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
    have h3 : q.re ^ 2 ≤ q.im ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (show 0 < squareRadius 1 q ^ 2 by positivity)
    nlinarith [sin_pi_div_four_sq]
  · intro h
    have h2 : q.re ^ 2 ≤ q.im ^ 2 := by nlinarith [sin_pi_div_four_sq]
    have h0 : 0 < q.im := by nlinarith [sin_pi_div_four_sq]
    rw [im_squarePoint, squareRadius_one_of_ge hq h2, abs_of_pos h0, inv_mul_cancel₀ h0.ne']

/-- The rays that meet the bottom. -/
theorem im_squarePoint_eq_neg_one_iff (hq : q.re ^ 2 + q.im ^ 2 = 1) :
    (squarePoint 1 q).im = -1 ↔ q.im ≤ -Real.sin (π / 4) := by
  have := im_squarePoint_eq_one_iff (q := ⟨q.re, -q.im⟩) (by simp only [neg_sq]; exact hq)
  have e : squareRadius 1 (⟨q.re, -q.im⟩ : ℂ) = squareRadius 1 q := by
    simp only [squareRadius, neg_sq]
  rw [im_squarePoint, e] at this
  simp only [mul_neg] at this
  rw [im_squarePoint, eq_neg_iff_add_eq_zero, le_neg, ← this, neg_eq_iff_eq_neg,
    ← eq_neg_iff_add_eq_zero]

/-- The ray of an annulus point meets the side, at its height. -/
theorem squarePoint_annulusParam (i : Fin 2) {t : ℝ} (ht : t ^ 2 ≤ 1) :
    squarePoint 1 (Circle.exp (annulusParam i t) : ℂ) = ⟨sideSign i, t⟩ := by
  have hc := Real.cos_arctan_pos t
  have hsin : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    rw [Real.sin_arctan, Real.cos_arctan]; ring
  have hre : (Circle.exp (annulusParam i t) : ℂ).re = sideSign i * Real.cos (Real.arctan t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_annulusParam]
  have him : (Circle.exp (annulusParam i t) : ℂ).im = t * Real.cos (Real.arctan t) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_annulusParam, hsin]
  have hq : (Circle.exp (annulusParam i t) : ℂ).re ^ 2 +
      (Circle.exp (annulusParam i t) : ℂ).im ^ 2 = 1 := circle_re_sq_add _
  rw [squarePoint_one_of_le hq (by
    rw [hre, him, mul_pow, mul_pow, sq (sideSign i), sideSign_mul_self]
    exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)), hre, him, abs_mul, abs_of_pos hc,
    show |sideSign i| = 1 by rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [sideSign],
    one_mul, mul_div_cancel_right₀ _ hc.ne', mul_div_cancel_right₀ _ hc.ne']

end GaugeAnalysis.KnotClosure

end
