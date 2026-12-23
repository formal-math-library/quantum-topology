import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.Lemmas.ComplementaryLemmas.DualFibration.Strictification

/-!
# `LM^⊗` and `Δᵒᵖ × [1]` as nerves of categories in a given universe

## Main definitions and results

* `InfinityCat.LMLinear.lmNerveIso`, `InfinityCat.LMLinear.deltaOpArrowIso`
* `InfinityCat.LMLinear.gammaFunctor`: the functor with nerve `lcutGammaNerve`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.LMLinear

/-- `LM^⊗` as the nerve of a category with small arrows. -/
def lmNerveIso : (nerve (ULift.{u} LM) : SSet.{u}) ≅ lmNerve.{u} where
  hom := { app := fun _ => ↾fun x => ULift.up (x ⋙ ULift.downFunctor) }
  inv := { app := fun _ => ↾fun x => x.down ⋙ ULift.upFunctor }

/-- `Δᵒᵖ × [1]` as the nerve of a category with small arrows. -/
def deltaOpArrowIso : (nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)) : SSet.{u}) ≅
    deltaOpArrowNerve.{u} :=
  (ComplementaryLemmas.nerveSmallIso (C := SimplexCategoryᵒᵖ × Fin 2)).symm

/-- The functor from `Δᵒᵖ × [1]` to `LM^⊗` with nerve `lcutGammaNerve`. -/
def gammaFunctor : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2) ⥤ ULift.{u} LM :=
  ULift.downFunctor ⋙ lcutGammaFunctor ⋙ ULift.upFunctor

/-- `lcutGammaNerve` is the nerve of `gammaFunctor`. -/
theorem deltaOpArrowIso_lcutGammaNerve :
    deltaOpArrowIso.{u}.hom ≫ lcutGammaNerve = nerveMap gammaFunctor ≫ lmNerveIso.hom :=
  rfl

end InfinityCat.LMLinear
