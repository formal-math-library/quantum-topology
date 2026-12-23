/-
The vector fields of infinitesimal isometries of the upper half-plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Infinitesimal isometries of the upper half-plane

A real matrix `A` moves the points of the upper half-plane with the velocity
`killing A z = -A₁₀ z² + (A₀₀ - A₁₁) z + A₀₁`.  If `A` is the generator of the translations along a
geodesic, traceless of determinant `-1/4`, then `axisWeight A z = y² / |killing A z|²` is
`1 / cosh² d`, where `d` is the distance of `z` from the geodesic.

## Main statements

* `FurtherNotions.WeilPetersson.killing_conj`: the field of a conjugate matrix.
* `FurtherNotions.WeilPetersson.axisWeight_conj`: the weight is invariant.
* `FurtherNotions.WeilPetersson.exists_conj_eq`: generators of translations are conjugate.
-/

open UpperHalfPlane Matrix
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.WeilPetersson

/-- The velocity with which the real matrix `A` moves the point `z`. -/
def killing (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  -A 1 0 * z ^ 2 + (A 0 0 - A 1 1) * z + A 0 1

/-- The square of the height of `z` over the speed with which `A` moves it. -/
def axisWeight (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) : ℝ :=
  z.im ^ 2 / ‖killing A z‖ ^ 2

/-- The field of a conjugate matrix. -/
theorem killing_conj (h : SL(2, ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) :
    killing (h * A * (h⁻¹ : SL(2, ℝ))) (h • z : ℍ) = killing A z / denom h z ^ 2 := by
  have hd : denom h z ≠ 0 := denom_ne_zero _ _
  have hdet : (h 0 0 : ℂ) * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.det_coe
    rw [det_fin_two] at this
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
  have hz : ((h • z : ℍ) : ℂ) = (h 0 0 * z + h 0 1) / (h 1 0 * z + h 1 1) := by
    rw [specialLinearGroup_apply]
    simp
  have hden : denom h z = h 1 0 * z + h 1 1 := by simp [denom]
  rw [hden] at hd ⊢
  rw [hz, eq_div_iff (pow_ne_zero 2 hd)]
  simp only [killing, SpecialLinearGroup.coe_inv, adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  push_cast
  generalize (h 0 0 : ℂ) = a at *
  generalize (h 0 1 : ℂ) = b at *
  generalize (h 1 0 : ℂ) = c at *
  generalize (h 1 1 : ℂ) = d at *
  have e : ∀ x y k w : ℂ, c * w + d ≠ 0 →
      (x * ((a * w + b) / (c * w + d)) ^ 2 + y * ((a * w + b) / (c * w + d)) + k) *
        (c * w + d) ^ 2 = x * (a * w + b) ^ 2 + y * (a * w + b) * (c * w + d) +
          k * (c * w + d) ^ 2 := by
    intro x y k w hw
    have hw' : w * c + d ≠ 0 := by rwa [mul_comm]
    field_simp
  rw [e _ _ _ _ hd]
  linear_combination (-A 1 0 * (z : ℂ) ^ 2 + (A 0 0 - A 1 1) * (z : ℂ) + A 0 1) *
    (a * d - b * c + 1) * hdet

/-- The weight is invariant. -/
theorem axisWeight_conj (h : SL(2, ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) :
    axisWeight (h * A * (h⁻¹ : SL(2, ℝ))) (h • z) = axisWeight A z := by
  have hd : denom h z ≠ 0 := denom_ne_zero _ _
  have him : (h • z).im = z.im / ‖denom h z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa using! UpperHalfPlane.im_smul_eq_div_normSq (h : GL (Fin 2) ℝ) z
  rw [axisWeight, killing_conj, him, axisWeight, norm_div, norm_pow]
  have := norm_ne_zero_iff.2 hd
  field_simp

/-- The generator of the translations along the imaginary axis. -/
def dilation : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 0; 0, -(1 / 2)]

/-- A generator of translations along a geodesic is conjugate to the one along the imaginary
axis. -/
theorem exists_conj_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 0 0 + A 1 1 = 0)
    (hA2 : 4 * A.det = -1) : ∃ m : SL(2, ℝ), A = m * dilation * (m⁻¹ : SL(2, ℝ)) := by
  suffices h : ∃ m : SL(2, ℝ), A * m = m * dilation by
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rw [← hm, Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [det_fin_two] at hA2
  have h11 : A 1 1 = -A 0 0 := by linear_combination hA
  rw [h11] at hA2
  have key : ∀ (a b c d : ℝ) (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = 1),
      A 0 0 * a + A 0 1 * c = a / 2 → A 0 0 * b + A 0 1 * d = -(b / 2) →
      A 1 0 * a - A 0 0 * c = c / 2 → A 1 0 * b - A 0 0 * d = -(d / 2) →
      ∃ m : SL(2, ℝ), A * m = m * dilation := fun a b c d h h1 h2 h3 h4 => ⟨⟨_, h⟩, by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, dilation, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, h11] <;>
      linarith⟩
  by_cases hc : A 1 0 = 0
  · rw [hc] at hA2 key
    have : (A 0 0 - 1 / 2) * (A 0 0 + 1 / 2) = 0 := by linear_combination -(1 / 4) * hA2
    rcases mul_eq_zero.1 this with h | h
    · have h0 : A 0 0 = 1 / 2 := by linear_combination h
      rw [h0] at key
      exact key 1 (-A 0 1) 0 1 (by simp [det_fin_two]) (by ring) (by ring) (by ring) (by ring)
    · have h0 : A 0 0 = -(1 / 2) := by linear_combination h
      rw [h0] at key
      exact key (A 0 1) (-1) 1 0 (by simp [det_fin_two]) (by ring) (by ring) (by ring) (by ring)
  · refine key ((A 0 0 + 1 / 2) / A 1 0) (A 0 0 - 1 / 2) 1 (A 1 0) ?_ ?_ ?_ ?_ ?_
    · rw [det_fin_two_of]
      field_simp
      ring
    · field_simp
      linear_combination -hA2
    · linear_combination -(1 / 4 : ℝ) * hA2
    · field_simp
      ring
    · ring

end FurtherNotions.WeilPetersson
