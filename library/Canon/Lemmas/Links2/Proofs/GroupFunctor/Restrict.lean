/-
Restriction of representations of a group functor, and trivial representations.
-/
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Published2.GroupFunctor.Restrict

/-!
# Restriction and trivial representations

The representations of a group functor in the proofs are the official ones, by the equivalence
`Published2.Links.GroupFunctor.toRep`. It takes restriction along a morphism of group functors to
the official restriction functor and the trivial actions to the official trivial representations.

## Main definitions and results

* `Published2.Links.GroupFunctor.restrictCompToRep`: the restriction functors agree.
* `Published2.Links.GroupFunctor.toRep_obj_trivial`: the trivial representations agree.
-/

universe u

open CategoryTheory

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

variable {k : Type u} [CommRing k] {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- **Restriction functors agree**, for every morphism of group functors over a commutative ring:
the isomorphism is the identity of the underlying modules. -/
def restrictCompToRep (α : H ⟶ G) :
    Canon.AlgebraicRep.restrict α ⋙ toRep H ≅ toRep G ⋙ Rep.restrict α :=
  NatIso.ofComponents fun V => Rep.isoOfLinearEquiv (LinearEquiv.refl k V.module) fun R g =>
    LinearMap.ext fun x =>
      have h := LinearMap.baseChange_id (R := k) (M := V.module) (A := R)
      (congrArg (V.action R ((α.app R).hom g)) (LinearMap.congr_fun h x)).trans
        (LinearMap.congr_fun h (V.action R ((α.app R).hom g) x)).symm

/-- **Trivial representations agree**, for every group functor and every module. -/
theorem toRep_obj_trivial (V : ModuleCat.{u} k) :
    (toRep G).obj (Canon.AlgebraicRep.trivial G V) = Rep.trivial G V := rfl

end Published2.Links.GroupFunctor
