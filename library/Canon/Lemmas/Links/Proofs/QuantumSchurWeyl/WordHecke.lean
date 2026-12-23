/-
The action of the Hecke algebra on words and on tensor space.
-/
import Canon.Lemmas.Links.Proofs.Hecke.WordTensor

/-!
# The Hecke algebra on words and on tensor space

`Published.Hecke.tensorRep` is Jimbo's representation of the Hecke algebra
`T i * T i = (q - q⁻¹) • T i + 1` of type A on the tensor power `V^{⊗n}` of a free module `V` with
the basis `e_0, …, e_{N-1}`.  `QuantumSchurWeyl.wordHecke` is an action of this Hecke algebra over a
field on the vector space with the words of length `n` in `N` letters as a basis.  They are the same
representation when the tensor `e_{w 0} ⊗ ⋯ ⊗ e_{w (n - 1)}` is read as the word `w`.

## Main statements

* `Published.Links.WordHecke.toWords_tensorRep`: the two representations agree.
-/

namespace Published.Links.WordHecke

open QuantumSchurWeyl WordTensor

variable {K : Type*} [Field K] {N n : ℕ}

/-- **The two representations agree.** `QuantumSchurWeyl.wordHecke` is the representation
`Published.Hecke.tensorRep` over a field: every element of the Hecke algebra acts in the same way on
tensors and on words. -/
theorem toWords_tensorRep (q : Kˣ) (x : HeckeAlgebraB K ((q : K) - ((q⁻¹ : Kˣ) : K)) 1 n) :
    toWords K N n (Hecke.tensorRep q N n x) = wordHecke q N n x :=
  DFunLike.congr_fun (HeckeAlgebraB.algHom_ext _ _
    (f := (toWords K N n).toAlgHom.comp (Hecke.tensorRep q N n)) fun i =>
      (toWords_tensorRep_T q i).trans (wordHecke_T q i).symm) x

end Published.Links.WordHecke
