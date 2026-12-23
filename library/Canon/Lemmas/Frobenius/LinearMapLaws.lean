/-
The laws of an algebra, written for its multiplication map and its unit map as linear maps.
-/
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The algebra laws for the linear structure maps

For an algebra `A` over a commutative semiring `k`, the multiplication map
`LinearMap.mul' k A : A ⊗ A → A` and the unit map `Algebra.linearMap k A : k → A` satisfy the
associativity and unit laws in the form in which they are stated for a product and a unit given
as linear maps.

## Main results

* `FrobeniusAlgebra.mul'_comp_rTensor_mul'`: associativity, `μ ∘ (μ ⊗ 1) = μ ∘ (1 ⊗ μ)`.
* `FrobeniusAlgebra.mul'_comp_rTensor_linearMap`, `FrobeniusAlgebra.mul'_comp_lTensor_linearMap`:
  the unit laws `μ ∘ (η ⊗ 1) = 1` and `μ ∘ (1 ⊗ η) = 1`.
-/

open scoped TensorProduct

namespace FrobeniusAlgebra

variable (k A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]

/-- The multiplication map of an algebra is associative: `μ ∘ (μ ⊗ 1) = μ ∘ (1 ⊗ μ)`. -/
theorem mul'_comp_rTensor_mul' :
    LinearMap.mul' k A ∘ₗ (LinearMap.mul' k A).rTensor A =
      LinearMap.mul' k A ∘ₗ (LinearMap.mul' k A).lTensor A ∘ₗ
        (TensorProduct.assoc k A A A).toLinearMap := by
  apply TensorProduct.ext_threefold
  intro a b c
  simp [mul_assoc]

/-- The unit map of an algebra is a left unit of its multiplication map: `μ ∘ (η ⊗ 1) = 1`. -/
theorem mul'_comp_rTensor_linearMap :
    LinearMap.mul' k A ∘ₗ (Algebra.linearMap k A).rTensor A =
      (TensorProduct.lid k A).toLinearMap := by
  apply TensorProduct.ext'
  intro r a
  simp [Algebra.smul_def]

/-- The unit map of an algebra is a right unit of its multiplication map: `μ ∘ (1 ⊗ η) = 1`. -/
theorem mul'_comp_lTensor_linearMap :
    LinearMap.mul' k A ∘ₗ (Algebra.linearMap k A).lTensor A =
      (TensorProduct.rid k A).toLinearMap := by
  apply TensorProduct.ext'
  intro a r
  simp [Algebra.smul_def, Algebra.commutes]

end FrobeniusAlgebra
