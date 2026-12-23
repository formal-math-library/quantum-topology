import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Traces of adjoint maps on `sl₂`

For a commutative ring `R`, the Lie algebra `sl (Fin 2) R` of trace-zero `2 × 2` matrices has the
coordinates `x ↦ (x₀₀, x₀₁, x₁₀)`.  In these coordinates the trace of `ad x ∘ ad y` is
`8 x₀₀ y₀₀ + 4 x₀₁ y₁₀ + 4 x₁₀ y₀₁`, and the trace of `ad x` is zero.
-/

namespace LieAlgebra.SpecialLinear

open Matrix

variable {R : Type*} [CommRing R]

/-- The lower right entry of a trace-zero `2 × 2` matrix is minus the upper left one. -/
theorem sl_two_apply_one_one (x : sl (Fin 2) R) : x.val 1 1 = -x.val 0 0 := by
  have h : Matrix.trace x.val = 0 := x.2
  rw [Matrix.trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The coordinates `x ↦ (x₀₀, x₀₁, x₁₀)` of `sl₂(R)`. -/
def slTwoCoords : sl (Fin 2) R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.val 0 0, x.val 0 1, x.val 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    show Matrix.trace (!![v 0, v 1; v 2, -v 0] : Matrix (Fin 2) (Fin 2) R) = 0
    simp [Matrix.trace_fin_two]⟩
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl
  left_inv x := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl_two_apply_one_one]
  right_inv v := by ext i; fin_cases i <;> rfl

/-- On `sl₂(R)` the trace of `ad x ∘ ad y` is `8 x₀₀ y₀₀ + 4 x₀₁ y₁₀ + 4 x₁₀ y₀₁`. -/
theorem trace_ad_comp_ad_sl_two (x y : sl (Fin 2) R) :
    LinearMap.trace R (sl (Fin 2) R) (LieAlgebra.ad R (sl (Fin 2) R) x ∘ₗ
        LieAlgebra.ad R (sl (Fin 2) R) y) =
      8 * x.val 0 0 * y.val 0 0 + 4 * x.val 0 1 * y.val 1 0 + 4 * x.val 1 0 * y.val 0 1 := by
  rw [← LinearMap.trace_conj' _ slTwoCoords,
    LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin 3))]
  simp only [Matrix.trace, Fin.sum_univ_three, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, LinearEquiv.conj_apply_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, Matrix.diag_apply]
  have hx := sl_two_apply_one_one x
  have hy := sl_two_apply_one_one y
  simp [slTwoCoords, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.sub_apply, hx, hy]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hy]
  ring

/-- On `sl₂(R)` every adjoint map has trace zero. -/
theorem trace_ad_sl_two (x : sl (Fin 2) R) :
    LinearMap.trace R (sl (Fin 2) R) (LieAlgebra.ad R (sl (Fin 2) R) x) = 0 := by
  rw [← LinearMap.trace_conj' _ slTwoCoords,
    LinearMap.trace_eq_matrix_trace R (Pi.basisFun R (Fin 3))]
  simp only [Matrix.trace, Fin.sum_univ_three, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr, LinearEquiv.conj_apply_apply, LieAlgebra.ad_apply, Matrix.diag_apply]
  have hx := sl_two_apply_one_one x
  simp [slTwoCoords, LieRing.of_associative_ring_bracket, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.sub_apply, hx]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hx]

end LieAlgebra.SpecialLinear
