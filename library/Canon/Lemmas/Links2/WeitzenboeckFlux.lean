/-
The mixed terms of the Weitzenböck formula.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The mixed terms of the Weitzenböck formula

* `Published2.WeitzenboeckFlux.mixed_terms`: an identity for symmetric operators on a space with a
  symmetric bilinear form.
* `Published2.WeitzenboeckFlux.traceForm`: the inner product `Re tr (A Bᴴ)` of complex matrices, for
  which the bracket with a Hermitian matrix is symmetric.
-/

noncomputable section

namespace Published2.WeitzenboeckFlux

open Matrix

/-- The mixed terms of the formula, for symmetric operators on a space with a symmetric bilinear
form. -/
theorem mixed_terms {M : Type*} [AddCommGroup M] [Module ℝ M] (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (hB : ∀ x y, B x y = B y x) (T : Fin 3 → M →ₗ[ℝ] M) (hT : ∀ i x y, B (T i x) y = B x (T i y))
    (w : Fin 3 → M) (a : Fin 3 → Fin 3 → M) (Q : Fin 3 → (Fin 3 → M) → ℝ)
    (hQ : ∀ i w, Q i w = ∑ j, B (w j) (T i (w j)) - 2 * ∑ j, B (w i) (T j (w j))) :
    (∑ i, ∑ j, B (a i j - a j i + (T i (w j) - T j (w i)))
        (a i j - a j i + (T i (w j) - T j (w i)))) / 2 +
        B (∑ i, a i i - ∑ i, T i (w i)) (∑ i, a i i - ∑ i, T i (w i)) =
      (∑ i, ∑ j, B (a i j - a j i) (a i j - a j i)) / 2 + B (∑ i, a i i) (∑ i, a i i) +
        ((∑ i, ∑ j, B (T i (w j) - T j (w i)) (T i (w j) - T j (w i))) / 2 +
          B (∑ i, T i (w i)) (∑ i, T i (w i))) +
        ∑ i, (Q i (w + a i) - Q i w - Q i (a i)) := by
  have h1 (x y : M) : B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
    simp only [map_add, LinearMap.add_apply, hB y x]
    ring
  have h2 (x y : M) : B (x - y) (x - y) = B x x + B y y - 2 * B x y := by
    simp only [map_sub, LinearMap.sub_apply, hB y x]
    ring
  have h3 (i j k l : Fin 3) : B (w j) (T i (a k l)) = B (a k l) (T i (w j)) := by
    rw [← hT, hB]
  simp only [h1, h2 (∑ i, a i i), Finset.sum_add_distrib, ← Finset.mul_sum, hQ]
  simp only [Fin.sum_univ_three, Pi.add_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, h3]
  ring

/-- The inner product `Re tr (A Bᴴ)` of complex matrices. -/
def traceForm : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => (A * Bᴴ).trace.re) (fun A B C => by simp [add_mul])
    (fun c A B => by simp) (fun A B C => by simp [mul_add]) (fun c A B => by simp)

/-- The inner product of complex matrices is symmetric. -/
theorem traceForm_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) : traceForm A B = traceForm B A := by
  have h : (B * Aᴴ).trace = star (A * Bᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  exact (congrArg Complex.re h).symm

/-- The bracket with a matrix, as a linear map. -/
def bracketMap (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := ⁅X, A⁆
  map_add' A B := by
    simp only [Ring.lie_def, mul_add, add_mul]
    abel
  map_smul' c A := by
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub, RingHom.id_apply]

/-- The bracket with a Hermitian matrix is symmetric for the inner product. -/
theorem traceForm_bracketMap {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : Xᴴ = X)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    traceForm (bracketMap X A) B = traceForm A (bracketMap X B) := by
  have h : (⁅X, A⁆ * Bᴴ).trace = (A * ⁅X, B⁆ᴴ).trace := by
    rw [Ring.lie_def, Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hX,
      sub_mul, mul_sub,
      trace_sub, trace_sub, mul_assoc X, trace_mul_comm X, mul_assoc, mul_assoc]
  exact congrArg Complex.re h

end Published2.WeitzenboeckFlux

end
