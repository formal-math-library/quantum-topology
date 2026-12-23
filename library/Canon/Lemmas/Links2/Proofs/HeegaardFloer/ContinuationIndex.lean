/-
The index of a class of Whitney discs in the proofs on the minus complex.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.ChainMap

/-!
# The Maslov index in the proofs on the minus complex

The proofs on the continuation maps of the minus complex speak of the classes of Whitney discs of
index `μ`, as `FloerAnalysis.MinusContinuation.Idx`.  This is the official relation
`HeegaardFloer.IsMaslovIndex` for the two families of curves of the diagram.

## Main statements

* `Published2.Links.ContinuationIndex.idx_iff_isMaslovIndex`
-/

open Set

namespace Published2.Links.ContinuationIndex

/-- **The indices agree**: a class of Whitney discs between two generators of a doubly pointed
diagram has index `μ` in the proofs exactly when `μ` is its Maslov index, for the tori of the lower
and upper curves of the diagram. -/
theorem idx_iff_isMaslovIndex {P : FloerAnalysis.DoublyPointed} {x y : P.D.Generator}
    (φ : FloerAnalysis.MinusContinuation.Cls x y) (μ : ℤ) :
    FloerAnalysis.MinusContinuation.Idx φ μ ↔
      HeegaardFloer.IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ :=
  Iff.rfl

end Published2.Links.ContinuationIndex
