import Canon.Lemmas.InfinityCat.TwistedArrow.Symmetry
import Canon.Published2.TwistedArrow.Opposite

/-!
# The twisted arrows of the opposite

A proof uses, for each simplicial set, an isomorphism of the twisted arrows of the opposite with the
twisted arrows of the simplicial set.  It is the component of the official natural isomorphism.

## Main results

* `Published2.Links.SimplicialSet.flipIso_eq_opIso_app`
-/

universe u

namespace Published2.Links.SimplicialSet

/-- The isomorphism between the twisted arrows of the opposite of a simplicial set and those of the
simplicial set is the component there of the official natural isomorphism. -/
theorem flipIso_eq_opIso_app (X : SSet.{u}) :
    SSet.TwistedArrow.flipIso X = TwistedArrow.opIso.app X :=
  rfl

end Published2.Links.SimplicialSet
