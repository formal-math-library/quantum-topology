/-
Full subcomplexes of the ordered complexes of the proofs.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.OrderedComplex
import Canon.Other.Proofs.Lemmas.Manifold.SplitComplex
import Canon.Published2.FullSubcomplex

/-!
# Full subcomplexes

`SharedLemmasB.orderedComplexEquiv` identifies the ordered complexes of the proofs with the official
ones that have all points of a set as vertices.  It takes full subcomplexes to full subcomplexes.

## Main results

* `Published2.Links.OrderedSimplex.orderedComplexEquiv_symm_pullback`
-/

namespace Published2.Links.OrderedSimplex

open SharedLemmasB (orderedComplexEquiv)

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- **Full subcomplexes.**  The part of an ordered complex on the image of an injective map is the
full subcomplex on that image: both have the same simplices and the same order. -/
theorem orderedComplexEquiv_symm_pullback (K : Canon.OrderedSimplicialComplex V) (f : W ↪ V) :
    (orderedComplexEquiv.symm (K.pullback f)).1 = fullSubcomplex (orderedComplexEquiv.symm K).1 f :=
  rfl

end Published2.Links.OrderedSimplex
