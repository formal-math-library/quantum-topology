/-
The Hecke algebra on words with the exchange operators, and Jimbo's representation.
-/
import Canon.Lemmas.Homfly.SkeinCategory.VectorPower
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published.Hecke.TensorSpace

/-!
# Jimbo's representation of the Hecke algebra in the basis of words

The proofs let the Hecke algebra act on the free module on words of length `n` in `N` letters, by
the scaled exchange operators (`Homfly.scaledRep`).  The official `Published.Hecke.tensorRep` is the
action on the tensor power `V^{⊗n}` of `V = K^N` by Jimbo's R-matrix.

## Main results

* `Published2.Links.HeckeAlgebra.toWords_tensorRep`: in the basis of words the official
  representation is that of the proofs.
-/

namespace Published2.Links.HeckeAlgebra

open HeckeAlgebraB QuantumSchurWeyl

variable {K : Type} [Field K] (q : Kˣ) (N n : ℕ)

/-- **Jimbo's representation agrees**: for every field `K`, every unit `q` and all `N` and `n`, the
official action of an element of the Hecke algebra on `V^{⊗n}` is in the basis of words its action
`Homfly.scaledRep` by exchange operators. -/
theorem toWords_tensorRep (h : HeckeAlgebraB K ((q : K) - (↑q⁻¹ : K)) 1 n) :
    toWords K N n (Published.Hecke.tensorRep q N n h) = Homfly.scaledRep q n h := by
  have e : (toWords K N n).toAlgHom.comp (Published.Hecke.tensorRep q N n) = Homfly.scaledRep q n :=
    algHom_ext _ _ fun i => by
      rw [Homfly.scaledRep, lift_T, AlgHom.comp_apply, Published.Hecke.tensorRep, lift_T]
      refine (conj_adjacentOperator q i).trans ?_
      rw [exchange, Units.val_inv_eq_inv_val, sq]
  exact DFunLike.congr_fun e h

end Published2.Links.HeckeAlgebra
