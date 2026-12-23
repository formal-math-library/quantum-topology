import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Small diagrams in the next universe

The nerve of a small category is that of its copy in the next universe with morphisms left in
the first one.

## Main definitions

* `LanglandsSpectral.liftShape J`: the isomorphism of nerves.
-/

universe u

open CategoryTheory

attribute [local instance] uliftCategory

noncomputable section

namespace LanglandsSpectral

/-- The nerve of the copy of a small category in the next universe is that of its small copy. -/
def liftShape (J : Type u) [SmallCategory J] :
    nerve (ULift.{u + 1} J) ≅ nerve (AsSmall.{u + 1} J) :=
  NatIso.ofComponents
    (fun d => Equiv.toIso
      { toFun := fun x : ComposableArrows (ULift.{u + 1} J) d.unop.len =>
          x ⋙ ULift.downFunctor ⋙ AsSmall.up
        invFun := fun x : ComposableArrows (AsSmall.{u + 1} J) d.unop.len =>
          x ⋙ AsSmall.down ⋙ ULift.upFunctor
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    fun _ => rfl

end LanglandsSpectral

end
