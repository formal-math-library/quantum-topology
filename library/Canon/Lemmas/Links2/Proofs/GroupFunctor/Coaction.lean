import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepFinite
import Canon.Published2.GroupFunctor.Coaction

/-!
# The coaction of a representation of a group functor

The functor `toRep` from the representations of the proofs to the official ones keeps the coaction
through a point of the group functor.

## Main results

* `Published2.Links.GroupFunctor.toRep_coaction`: the coactions agree.
-/

universe u

open CategoryTheory

namespace Published2.Links.GroupFunctor

/-- **Coactions agree.** For every representation of a group functor over a commutative ring and
every point of the group functor the coaction `Canon.AlgebraicRep.coaction` of the proofs is the
official one. -/
theorem toRep_coaction {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {U : CommAlgCat.{u} k} (w : G.obj U) (V : Canon.AlgebraicRep G) :
    Canon.AlgebraicRep.coaction w V = ((toRep G).obj V).coaction w := rfl

end Published2.Links.GroupFunctor
