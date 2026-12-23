/-
Vectors in the comodules of `O_q(SL_n)` in the proofs and the official ones.
-/
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Lemmas.VerlindeSL.SymmetricInvariants
import Canon.Lemmas.VerlindeSL.VectorObject
import Canon.Published.Hecke.TensorSpace
import Canon.Published2.OqSL.VectorObject

/-!
# Vectors in the comodules of `O_q(SL_n)`

The proofs write the tensor powers of the vector comodule in the basis of words, with the Hecke
algebra of the parameter `q²`.

## Main results

* `Published2.Links.VerlindeSL.vectorObj_eq`: the vector objects of the Verlinde category agree;
* `Published2.Links.VerlindeSL.map_wordEquiv_blockSymmetric`: the quantum symmetric tensors, which
  are officially those that are symmetric in one block, agree in the basis of words.
-/

open QuantumGroup HeckeAlgebraB HeckeAlgebraB.TensorRep

namespace Published2.Links.VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- **The vector objects of the Verlinde category agree.** -/
theorem vectorObj_eq : VerlindeSL.Ver.vectorObj q n = Published2.OqSL.vectorObject q n :=
  rfl

/-- **The quantum symmetric tensors agree** in the basis of words, for every degree. -/
theorem map_wordEquiv_blockSymmetric (m : ℕ) :
    (Published.Hecke.blockSymmetric q n fun _ : Fin m => ()).map
        (QuantumSchurWeyl.wordEquiv ℂ n m : _ →ₗ[ℂ] (Fin m → Fin n) →₀ ℂ) =
      VerlindeSL.symmetricTensors q n m := by
  refine Submodule.ext fun v => ?_
  rw [Submodule.mem_map_equiv, VerlindeSL.mem_symmetricTensors_iff,
    Published.Hecke.blockSymmetric, Submodule.mem_iInf]
  refine forall_congr' fun i => ?_
  rw [iInf_pos rfl, Module.End.mem_eigenspace_iff, Published.Hecke.tensorRep, lift_T,
    ← (QuantumSchurWeyl.wordEquiv ℂ n m).injective.eq_iff, map_smul, LinearEquiv.apply_symm_apply]
  have h := LinearMap.congr_fun (QuantumSchurWeyl.conj_adjacentOperator (K := ℂ) (N := n) q i) v
  have hT : OqSL.wordRep q n m (T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) i) =
      (q : ℂ) • QuantumSchurWeyl.exchange (q : ℂ) (posL i) (posR i) := by
    rw [QuantumSchurWeyl.exchange, smul_smul, mul_inv_cancel₀ q.ne_zero, one_smul, ← sq]
    exact rep_T _ _ _ _ _ i
  rw [hT, LinearMap.smul_apply, ← h, sq, mul_smul]
  exact (smul_right_injective _ q.ne_zero).eq_iff.symm

end Published2.Links.VerlindeSL
