import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action

/-!
# The operad of left modules and its approximation, as nerves of categories

The nerve of `LM^⊗` and the functor `γ` from `Δᵒᵖ × [1]` to `LM^⊗`, in a larger universe.

## Main definitions

* `InfinityCat.lmNerveIso`: the lift of the nerve of `LM^⊗` is the nerve of a category.
* `InfinityCat.lmGamma`: the functor `γ` (Lurie, *Higher algebra*, Remark 4.2.2.8).
-/

universe u

open CategoryTheory SSet

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

/-- The nerve of `LM^⊗`, lifted to a larger universe, as the nerve of a category. -/
def lmNerveIso : lmNerve.{u} ≅ nerve (ULift.{u} LM) where
  hom := { app := fun _ => ↾fun x => x.down ⋙ ULift.upFunctor, naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun x => ULift.up (x ⋙ ULift.downFunctor), naturality := fun _ _ _ => rfl }

/-- The functor `γ` to `LM^⊗`, in a larger universe. -/
def lmGamma : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2) ⥤ ULift.{u} LM :=
  ULift.downFunctor ⋙ lcutGammaFunctor ⋙ ULift.upFunctor

end InfinityCat

end
