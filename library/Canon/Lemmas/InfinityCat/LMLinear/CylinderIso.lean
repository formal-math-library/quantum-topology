/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule.Action
import Canon.Lemmas.FurtherTheory.InfinityCat.AssociativeCut

/-!
# The cylinder over `N(Δᵒᵖ)` is the nerve of `Δᵒᵖ × [1]`

## Main definitions

* `InfinityCat.LMLinear.cylinderIso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open FurtherTheory

noncomputable section

namespace InfinityCat.LMLinear

/-- **The cylinder over `N(Δᵒᵖ)`** as the nerve of `Δᵒᵖ × [1]`. -/
def cylinderIso : NDelta.{u} 1 ⊗ Δ[1] ≅ deltaOpArrowNerve.{u} where
  hom :=
    { app _ := ↾fun x => (x.1 ⋙ AssociativeCut.toSimplexOp).prod'
        (stdSimplex.objEquiv x.2).toOrderHom.monotone.functor ⋙ AsSmall.up
      naturality _ _ _ := rfl }
  inv := lift
    { app _ := ↾fun x => x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _ ⋙
        AssociativeCut.ofSimplexOp
      naturality _ _ _ := rfl }
    { app _ := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        (x ⋙ AsSmall.down ⋙ CategoryTheory.Prod.snd _ _).toOrderHom)
      naturality _ _ _ := rfl }
  hom_inv_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · ext n x
      exact congrArg (fun F => x.1 ⋙ F) AssociativeCut.toSimplexOp_comp_ofSimplexOp
    · ext n x
      exact SSet.stdSimplex.ext _ _ fun _ => rfl
  inv_hom_id := rfl

end InfinityCat.LMLinear
