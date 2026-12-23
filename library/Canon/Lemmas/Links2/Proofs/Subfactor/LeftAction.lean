import Canon.Lemmas.Links2.Proofs.Subfactor.TraceSpace
import Canon.Other.Proofs.Subfactor.Index

/-!
# The left action of a subfactor

The proofs let a subfactor `N` of `M` act on `L²(M)` by left multiplication.  This is the official
left action of `M` on the Hilbert space of the trace, restricted to `N`.
-/

open Canon FiniteVonNeumannAlgebra

namespace Published2.Links.Subfactor

variable {M : Type*} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- For every subfactor `N` of `M` the isomorphism of the two Hilbert spaces `L²(M)` carries the
action of an element of `N` to the official left multiplication by this element. -/
theorem l2Equiv_leftAction (N : Canon.Subfactor M) (x : N) (ξ : L2 M) :
    l2Equiv M (N.leftAction x ξ) = (traceState M).leftMul (x : M) (l2Equiv M ξ) :=
  l2Equiv_leftMul M x ξ

end Published2.Links.Subfactor
