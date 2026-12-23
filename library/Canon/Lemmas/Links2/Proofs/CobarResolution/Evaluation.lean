import Canon.FusionFieldTheory.Proofs.Rotation.Evaluation
import Canon.Lemmas.Links2.Proofs.CobarResolution.Replacement

/-!
# The evaluation of coherent transformations

Evaluation of homotopy coherent transformations from `F` to `G` at the simplices of `F` is the
natural transformation `FusionFieldTheory.Rotation.evaluation` from the product of `F` with the
space of these transformations to the cobar construction of `G`. It is the natural transformation
for which every simplex of that space corresponds, in the official sense, to its own evaluation.

## Main results

* `Published2.Links.CobarResolution.corresponds_iff_evaluation`: a simplex corresponds to its
  evaluation.
* `Published2.Links.CobarResolution.forall_corresponds_iff`: only evaluation has this property.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite
open Published3 (cobarDiagram)

universe u

namespace Published2.Links.CobarResolution

open Published2.CobarResolution FusionFieldTheory.Rotation

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- The evaluation at a simplex of the space of coherent transformations is the natural
transformation of this simplex. -/
theorem whiskerLeft_comp_evaluation {Δ : SimplexCategoryᵒᵖ}
    (φ : (HigherCat.coherentNat F G).obj Δ) :
    Functor.whiskerLeft F ((tensoringRight SSet.{u}).map (SSet.yonedaEquiv.symm φ)) ≫
        evaluation F G =
      (HigherCat.Bridge.coherentNatIso F G).hom.app Δ φ :=
  congrArg (fun ψ => ψ.app Δ φ)
    (Canon.mapSpace.homEquiv.symm_apply_apply (HigherCat.Bridge.coherentNatIso F G).hom)

/-- **A simplex of the space of coherent transformations corresponds to its evaluation**, and to no
other natural transformation. -/
theorem corresponds_iff_evaluation {Δ : SimplexCategoryᵒᵖ}
    (φ : (HigherCat.coherentNat F G).obj Δ)
    (α : F ⊗ (Functor.const D).obj (SSet.stdSimplex.obj Δ.unop) ⟶ (cobarDiagram D).obj G) :
      Corresponds φ.1 α ↔
      (tensorConst F _).hom ≫
        Functor.whiskerLeft F ((tensoringRight SSet.{u}).map (SSet.yonedaEquiv.symm φ)) ≫
          evaluation F G ≫ (replacementIso G).hom = α := by
  rw [corresponds_iff_coherentNatIso, ← whiskerLeft_comp_evaluation, Category.assoc]

/-- **Only evaluation has this property.** -/
theorem forall_corresponds_iff
    (ev : F ⊗ (Functor.const D).obj (HigherCat.coherentNat F G) ⟶ (cobarDiagram D).obj G) :
    (∀ (Δ : SimplexCategoryᵒᵖ) (φ : (HigherCat.coherentNat F G).obj Δ),
        Corresponds φ.1 (F ◁ (Functor.const D).map (SSet.yonedaEquiv.symm φ) ≫ ev)) ↔
      (tensorConst F _).hom ≫ evaluation F G ≫ (replacementIso G).hom = ev := by
  have key (Δ : SimplexCategoryᵒᵖ) (φ : (HigherCat.coherentNat F G).obj Δ) :
      Corresponds φ.1 (F ◁ (Functor.const D).map (SSet.yonedaEquiv.symm φ) ≫ ev) ↔
        (Canon.mapSpace.homEquiv.symm (evaluation F G)).app Δ φ =
          (Canon.mapSpace.homEquiv.symm
            ((tensorConst F _).inv ≫ ev ≫ (replacementIso G).inv)).app Δ φ := by
    refine (corresponds_iff_evaluation φ _).trans ?_
    rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.eq_comp_inv, Category.assoc, Category.assoc]
    rfl
  simp only [key]
  rw [← Iso.eq_inv_comp, ← Iso.eq_comp_inv, Category.assoc]
  refine ⟨fun h => Canon.mapSpace.homEquiv.symm.injective ?_, fun h _ _ => h ▸ rfl⟩
  exact SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => h Δ φ

end Published2.Links.CobarResolution
