/-
Slices of the coaction are the action of linear forms.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.InternalHom
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Published2.GroupFunctor.DualAction

/-!
# Slices of the coaction

For a representation of a product of two group functors, the proofs turn a linear form on the
coefficients of a point of the first factor into a linear map of the representation, the slice of
the coaction (`FactorizationHomology.Bridge.sliceMap`).  This is the official action of linear forms
on a representation.

## Main results

* `Published2.Links.GroupFunctor.sliceMap_eq_dualAction`.
-/

universe u

open CategoryTheory FactorizationHomology.Bridge

namespace Published2.Links.GroupFunctor

/-- **Slices of the coaction are the action of linear forms.**  Let the group functor `G` over a
field be the product of two group functors, `w` a point of the first factor with values in an
algebra `U`, and `X` a representation of `G`.  The slice of the coaction through `w` by a linear
form `φ` on `U` is the endomorphism with which `φ` acts on `X` through the point of `G` that `w`
gives. -/
theorem sliceMap_eq_dualAction {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    {α : G ⟶ G₁} {β : G ⟶ G₂} (h : IsPointsProduct α β) {U : CommAlgCat.{u} k} (w : G₁.obj U)
    (X : Canon.AlgebraicRep G) (φ : Module.Dual k U) :
    sliceMap h w X φ = ((toRep G).obj X).dualAction (h.left.app U w) φ :=
  rfl

end Published2.Links.GroupFunctor
