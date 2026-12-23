/-
The pointwise norm of pairs of forms on the 3-sphere as a quadratic form.
-/
import Canon.InstantonFloer.Orbifold
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The pointwise norm as a quadratic form

The pointwise norm of pairs of a function and a 1-form is the square root of a quadratic form in the
value at the point.

## Main results

* `SingularInstanton.exists_quadraticForm_eq`: quadratic forms with given coefficients.
* `SingularInstanton.exists_pairNorm_eq`: that of the pointwise norm.
-/

open scoped Quaternion RealInnerProductSpace

namespace SingularInstanton

/-- Quadratic forms with given coefficients. -/
theorem exists_quadraticForm_eq (c : ℝ) (l : Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ) :
    ∃ q : QuadraticForm ℝ (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])), ∀ v, q v = c * ‖v.1‖ ^ 2 +
      ∑ i, l i * ⟪v.1, v.2 i⟫ + ∑ i, ∑ j, g i j * ⟪v.2 i, v.2 j⟫ := by
  let B : LinearMap.BilinForm ℝ (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) := LinearMap.mk₂ ℝ
    (fun v w => c * ⟪v.1, w.1⟫ + ∑ i, l i * ⟪v.1, w.2 i⟫ + ∑ i, ∑ j, g i j * ⟪v.2 i, w.2 j⟫)
    (fun u v w => by simp [inner_add_left, mul_add, Finset.sum_add_distrib]; ring)
    (fun r v w => by simp [inner_smul_left, mul_left_comm, mul_add, Finset.mul_sum])
    (fun u v w => by simp [inner_add_right, mul_add, Finset.sum_add_distrib]; ring)
    (fun r v w => by simp [inner_smul_right, mul_left_comm, mul_add, Finset.mul_sum])
  exact ⟨B.toQuadraticMap, fun v => by simp [B]⟩

/-- The norm of pairs of a function and a 1-form on the sphere. -/
theorem exists_pairNorm_eq (G : Gram) :
    ∃ q : ℝ → ℍ[ℝ] → QuadraticForm ℝ (ℍ[ℝ] × (Fin 3 → ℍ[ℝ])), ∀ (u : PairPath) t x,
      pairNorm G (u t) x = Real.sqrt (q t x ((u t).1 x, fun a => (u t).2 a x)) := by
  choose q hq using fun x => exists_quadraticForm_eq 1 0 fun i j => (G x)⁻¹ i j
  exact ⟨fun _ => q, fun u t x => by simp [pairNorm, hq]⟩

end SingularInstanton
