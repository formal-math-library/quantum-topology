import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.QuantumGroup.JimboRMatrix

/-!
# The exchange operator of the vector comodule

The exchange operator of the tensor square of the vector comodule of `O_q(SL_n)`, the action of the
generator of the Hecke algebra on two strands with eigenvalues `q²` and `-1`, is `q` times Jimbo's
R-matrix, whose eigenvalues are `q` and `-q⁻¹`.

## Main results

* `Published2.Links.QuantumGroup.toLinearMap_vectorExchange`
-/

open scoped TensorProduct

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup HeckeAlgebraB.TensorRep

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- For every field, every unit `q` and every `n`, the exchange operator on the tensor square of the
vector comodule is `q` times the official R-matrix of Jimbo. -/
theorem toLinearMap_vectorExchange :
    (FDComod.Hom.toLinearMap (OqSL.vectorExchange q n) :
        (Fin n → k) ⊗[k] (Fin n → k) →ₗ[k] (Fin n → k) ⊗[k] (Fin n → k)) =
      (q : k) • jimboRMatrix q n := by
  refine ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext fun ⟨a, b⟩ ↦ ?_
  rw [LinearMap.smul_apply, jimboRMatrix, Module.Basis.constr_basis,
    Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  refine (OqSL.toLinearMap_vectorExchange_single q n a b).trans ?_
  rcases lt_trichotomy a b with h | rfl | h
  · simp [alpha, beta, h, h.ne, h.not_gt]
  · simp [alpha, beta, smul_smul, sq]
  · simp [alpha, beta, h, h.ne', h.not_gt, smul_smul, mul_sub, sq, add_comm]

end Published2.Links.QuantumGroup
