/-
The tensor-space representation of the Hecke algebra in the proofs as Jimbo's representation.
-/
import Canon.Lemmas.LinkPoly.MortonCromwell.Trace
import Canon.Lemmas.QuantumSchurWeyl.Transport
import Canon.Published.Hecke.TensorSpace

/-!
# Jimbo's representation on words

The proofs about the HOMFLY polynomial of closed braids let the Hecke algebra act on combinations of
words of length `n` in `N` letters.  With the word `f` read as the tensor of the basis vectors
`e_(f 0) ⊗ ⋯ ⊗ e_(f (n - 1))` this is Jimbo's representation on the tensor power.

## Main results

* `Published3.Links.JimboRep.scaledRep_eq`
-/

open HeckeAlgebraB
open Published.Hecke (tensorRep)

namespace Published3.Links.JimboRep

variable {K : Type*} [Field K]

/-- **The representation on words is Jimbo's representation** in the basis of the tensor power that
consists of the tensors of basis vectors. -/
theorem scaledRep_eq (N n : ℕ) {s : K} (hs : s ≠ 0) (x : HeckeAlgebraB K (s - s⁻¹) 1 n) :
    LinkPoly.MortonCromwell.scaledRep N s hs n x =
      (QuantumSchurWeyl.wordEquiv K N n).conj (tensorRep (Units.mk0 s hs) N n x) := by
  have h : LinkPoly.MortonCromwell.scaledRep N s hs n =
      (QuantumSchurWeyl.toWords K N n).toAlgHom.comp (tensorRep (Units.mk0 s hs) N n) :=
    algHom_ext _ _ fun i => by
      refine (LinkPoly.MortonCromwell.scaledRep_T s hs i).trans ?_
      refine Eq.trans ?_ (congrArg (QuantumSchurWeyl.toWords K N n)
        (lift_T _ _ _ _ _ _ i)).symm
      exact (QuantumSchurWeyl.conj_adjacentOperator (Units.mk0 s hs) i).symm
  exact DFunLike.congr_fun h x

end Published3.Links.JimboRep
