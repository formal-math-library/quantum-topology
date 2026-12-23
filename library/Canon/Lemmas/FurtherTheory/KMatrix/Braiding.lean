/-
The coproduct law of a universal K-matrix, with the braiding and with the R-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.Reflection

/-!
# The two forms of the coproduct law of a universal K-matrix

Let `R = R^U₂₁` be the universal R-matrix of `U_q(𝔤)` with its legs exchanged, so that the braiding
is `c = flip ∘ R`.

* `FurtherTheory.rTensor_mul_flipTwo_eq_braiding`:
  `(K ⊗ 1) R^φ₂₁ (1 ⊗ K) R = (K ⊗ 1) c^φ (K ⊗ 1) c` on every `M ⊗ N`.
-/

universe u

open scoped TensorProduct

namespace FurtherTheory

open QuantumGroup QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  [CharZero k] {s : kˣ} [Fact C.IsFiniteType] [Fact (∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)]
  {φ : Uq k (s ^ C.index) (RootDatum.rootLattice C) ≃ₐc[k]
    Uq k (s ^ C.index) (RootDatum.rootLattice C)}
  {K : completion C (s ^ C.index)}

/-- The composite `(K ⊗ 1) R^φ₂₁ (1 ⊗ K) R` on `M ⊗ N`, for `R = R^U₂₁`, is
`(K_M ⊗ 1) c_{N^φ,M} (K_N ⊗ 1) c_{M,N}`. -/
theorem rTensor_mul_flipTwo_eq_braiding (M N : OIntRep C (s ^ C.index)) :
    ((K.1 M).rTensor N.V * flipTwo (twistTwo φ (flipTwo (universalRMatrix C s).1)) M N *
        (K.1 N).lTensor M.V * flipTwo (universalRMatrix C s).1 M N) =
      (K.1 M).rTensor N.V ∘ₗ braiding (N.twist φ) M ∘ₗ (K.1 N).rTensor M.V ∘ₗ braiding M N := by
  refine LinearMap.ext fun t => ?_
  simp only [Module.End.mul_apply, LinearMap.comp_apply]
  have hY : ∀ y : N.V ⊗[k] M.V, (K.1 N).lTensor M.V (TensorProduct.comm k N.V M.V y) =
      TensorProduct.comm k N.V M.V ((K.1 N).rTensor M.V y) := fun y => by
    rw [← comm_comp_rTensor, TensorProduct.comm_comm]
  refine congrArg ((K.1 M).rTensor N.V) ?_
  change TensorProduct.comm k N.V M.V (TensorProduct.comm k M.V N.V ((universalRMatrix C s).1 M
    (N.twist φ) (TensorProduct.comm k N.V M.V (TensorProduct.comm k M.V N.V
      ((K.1 N).lTensor M.V (TensorProduct.comm k N.V M.V (braiding M N t))))))) = _
  rw [hY, TensorProduct.comm_comm]
  exact TensorProduct.comm_comm ..

end FurtherTheory
