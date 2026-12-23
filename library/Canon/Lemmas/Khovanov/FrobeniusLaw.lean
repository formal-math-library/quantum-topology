/-
The Frobenius law for the comultiplication of Khovanov's Frobenius algebra.
-/
import Canon.Frobenius.Basic
import Canon.Lemmas.Khovanov.Frobenius

/-!
# The Frobenius law for Khovanov's comultiplication

The product of the dual numbers `R[ε]` and the coalgebra structure `KhovanovB.coalgebra R`, whose
comultiplication is `KhovanovB.comul` and whose counit is `KhovanovB.counit`, satisfy the
Frobenius law `Δ ∘ m = (m ⊗ 1) ∘ (1 ⊗ Δ) = (1 ⊗ m) ∘ (Δ ⊗ 1)`.
-/

open scoped TensorProduct DualNumber

namespace KhovanovB

variable (R : Type*) [CommRing R]

/-- With the product of the dual numbers, the coalgebra of `KhovanovB.comul` and
`KhovanovB.counit` is a Frobenius algebra. -/
theorem frobeniusAlgebra_coalgebra : @FrobeniusAlgebra R R[ε] _ _ _ (coalgebra R) := by
  let _ := coalgebra R
  have hc : (Coalgebra.comul : R[ε] →ₗ[R] R[ε] ⊗[R] R[ε]) = comul R := rfl
  constructor
  · rw [hc]
    apply dualNumber_tensor_linearMap_ext <;> simp [TensorProduct.tmul_add, add_comm]
  · rw [hc]
    apply dualNumber_tensor_linearMap_ext <;> simp [TensorProduct.add_tmul, add_comm]

end KhovanovB
