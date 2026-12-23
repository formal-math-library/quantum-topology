/-
The side of a geodesic and the distance from it in the upper half-plane.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Killing

/-!
# Sides of a geodesic

A traceless matrix `A` of determinant `-1/4` generates the translations along a geodesic of the
upper half-plane.  The hyperbolic sine of the distance of `z` from it, with a positive sign on the
left, is a fraction of polynomials.

## Main statements

* `FurtherNotions.WeilPetersson.axisWeight_eq`: the weight in terms of the distance.
* `FurtherNotions.WeilPetersson.axisSinh_conj`: the signed distance is invariant.
* `FurtherNotions.WeilPetersson.one_add_sq_axisSinh_le`: the distances of two points from all geodesics
  are comparable.
-/

open Complex Matrix
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace FurtherNotions.WeilPetersson

/-- The hyperbolic sine of the distance from `z` to the axis of `A`, positive on the left. -/
def axisSinh (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℝ :=
  (A 1 0 * (z.re ^ 2 + z.im ^ 2) + (A 1 1 - A 0 0) * z.re - A 0 1) / z.im

/-- The real part of the velocity. -/
theorem killing_re (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (killing A z).re = -A 1 0 * (z.re ^ 2 - z.im ^ 2) + (A 0 0 - A 1 1) * z.re + A 0 1 := by
  simp only [killing, pow_two, add_re, mul_re, neg_re, neg_im, sub_re, sub_im, ofReal_re,
    ofReal_im, mul_im]
  ring

/-- The imaginary part of the velocity. -/
theorem killing_im (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    (killing A z).im = -A 1 0 * (2 * z.re * z.im) + (A 0 0 - A 1 1) * z.im := by
  simp only [killing, pow_two, add_im, mul_re, neg_re, neg_im, sub_re, sub_im, ofReal_re,
    ofReal_im, mul_im]
  ring

variable {A B : Matrix (Fin 2) (Fin 2) ℝ}

/-- The speed of a translation at a point grows with the distance from the axis. -/
theorem normSq_killing (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) {z : ℂ} (hz : 0 < z.im) :
    normSq (killing A z) = z.im ^ 2 * (1 + axisSinh A z ^ 2) := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  rw [Matrix.det_fin_two, hA'] at hA2
  rw [normSq_apply, killing_re, killing_im, axisSinh, hA']
  field_simp
  linear_combination (-z.im ^ 2) * hA2

/-- The velocity has no zero. -/
theorem killing_ne_zero (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) {z : ℂ} (hz : 0 < z.im) :
    killing A z ≠ 0 :=
  normSq_pos.1 (by rw [normSq_killing hA hA2 hz]; positivity)

/-- The weight in terms of the distance. -/
theorem axisWeight_eq (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) (z : ℍ) :
    axisWeight A z = (1 + axisSinh A z ^ 2)⁻¹ := by
  have hz := z.im_pos
  rw [axisWeight, ← normSq_eq_norm_sq, normSq_killing hA hA2 hz, UpperHalfPlane.coe_im]
  field_simp

/-- The trace of the product of two generators, from their velocities at a point. -/
theorem two_mul_trace_mul (hA : A 0 0 + A 1 1 = 0) (hB : B 0 0 + B 1 1 = 0) {z : ℂ}
    (hz : 0 < z.im) : 2 * (A * B).trace =
      ((killing A z).re * (killing B z).re + (killing A z).im * (killing B z).im) / z.im ^ 2 -
        axisSinh A z * axisSinh B z := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  have hB' : B 1 1 = -B 0 0 := by linear_combination hB
  simp only [killing_re, killing_im, axisSinh, hA', hB', Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  field_simp
  ring

/-- The signed distance is invariant. -/
theorem axisSinh_conj (h : SL(2, ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) :
    axisSinh (h * A * (h⁻¹ : SL(2, ℝ))) (h • z : ℍ) = axisSinh A z := by
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by rw [← Matrix.det_fin_two, h.2]
  have hy : 0 < z.im := z.im_pos
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [axisSinh, Complex.div_re, Complex.div_im, Matrix.mul_apply,
    SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Fin.sum_univ_two, ← add_div, ← sub_div,
    div_pow, normSq_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, add_re, mul_re, ofReal_re, ofReal_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, sub_zero, add_im, mul_im, add_zero,
    of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
  generalize h 0 0 = a at *
  generalize h 0 1 = b at *
  generalize h 1 0 = c at *
  generalize h 1 1 = d at *
  generalize z.re = x at *
  generalize z.im = y at *
  have hI : a * y * (c * x + d) - (a * x + b) * (c * y) = y := by linear_combination y * hdet
  rw [hI]
  have hN : (c * x + d) * (c * x + d) + c * y * (c * y) ≠ 0 := fun h => by
    have h1 : c * y = 0 := by nlinarith [mul_self_nonneg (c * x + d), mul_self_nonneg (c * y)]
    have h2 : c * x + d = 0 := by nlinarith [mul_self_nonneg (c * x + d)]
    rw [h1, h2, mul_zero, mul_zero, sub_zero] at hI
    exact hy.ne hI
  have hI2 : ((a * x + b) * (c * x + d) + a * y * (c * y)) ^ 2 + y ^ 2 =
      ((a * x + b) ^ 2 + (a * y) ^ 2) * ((c * x + d) * (c * x + d) + c * y * (c * y)) := by
    linear_combination (-(a * y * (c * x + d) - (a * x + b) * (c * y)) - y) * hI
  rw [hI2]
  generalize hNe : (c * x + d) * (c * x + d) + c * y * (c * y) = N at *
  field_simp
  rw [← hNe]
  linear_combination (a * d - b * c + 1) *
    (A 1 0 * (x ^ 2 + y ^ 2) + (A 1 1 - A 0 0) * x - A 0 1) * hdet

/-- A sum of three terms against the largest coefficient. -/
theorem one_add_sq_le {c e f s p q : ℝ} (hc : 1 ≤ c) (he : e ^ 2 ≤ c ^ 2) (hf : f ^ 2 ≤ c ^ 2)
    (h : p ^ 2 + q ^ 2 = 1 + s ^ 2) :
    1 + (c * s + e * p - f * q) ^ 2 ≤ 7 * c ^ 2 * (1 + s ^ 2) := by
  have h3 : (c * s + e * p - f * q) ^ 2 ≤ 3 * (c ^ 2 * s ^ 2 + e ^ 2 * p ^ 2 + f ^ 2 * q ^ 2) := by
    linarith [sq_nonneg (c * s - e * p), sq_nonneg (c * s + f * q), sq_nonneg (e * p + f * q)]
  have h4 : e ^ 2 * p ^ 2 + f ^ 2 * q ^ 2 ≤ c ^ 2 * (1 + s ^ 2) := by
    rw [← h, mul_add]
    gcongr
  have h5 : 1 * (1 + s ^ 2) ≤ c ^ 2 * (1 + s ^ 2) := by
    gcongr
    exact one_le_pow₀ hc
  nlinarith [sq_nonneg s, sq_nonneg c]

/-- The distances of two points from all geodesics are comparable. -/
theorem one_add_sq_axisSinh_le (hA : A 0 0 + A 1 1 = 0) (hA2 : 4 * A.det = -1) {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) : 1 + axisSinh A z ^ 2 ≤
      7 * (((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im)) ^ 2 *
        (1 + axisSinh A w ^ 2) := by
  have hA' : A 1 1 = -A 0 0 := by linear_combination hA
  have hn := normSq_killing hA hA2 hw
  have key : axisSinh A z =
      ((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) * axisSinh A w +
        ((z.re - w.re) ^ 2 + z.im ^ 2 - w.im ^ 2) / (2 * z.im * w.im) *
          ((killing A w).re / w.im) -
        2 * (z.re - w.re) * w.im / (2 * z.im * w.im) * ((killing A w).im / w.im) := by
    rw [killing_re, killing_im, axisSinh, axisSinh, hA']
    field_simp
    ring
  rw [key]
  refine one_add_sq_le ?_ ?_ ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]
  · rw [div_pow, div_pow]
    gcongr ?_ / _
    refine sq_le_sq' ?_ ?_ <;> nlinarith [sq_nonneg (z.re - w.re), sq_nonneg z.im, sq_nonneg w.im]
  · rw [div_pow, div_pow]
    gcongr ?_ / _
    refine sq_le_sq' ?_ ?_ <;> nlinarith [sq_nonneg (z.re - w.re + w.im),
      sq_nonneg (z.re - w.re - w.im), sq_nonneg z.im]
  · rw [normSq_apply] at hn
    field_simp
    linear_combination hn

end FurtherNotions.WeilPetersson
