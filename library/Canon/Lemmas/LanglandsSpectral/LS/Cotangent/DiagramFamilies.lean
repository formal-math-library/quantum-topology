import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents

/-!
# Families of diagrams of simplicial modules

A small diagram of endofunctors, or of functors between categories, is a family of diagrams of
their values, parametrised by the nerve of the source.

## Main definitions

* `LanglandsSpectral.diagramFamily`.

## Main results

* `LanglandsSpectral.diagramFamily_at_object`, `LanglandsSpectral.diagramFamily_at_parameter`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

namespace LanglandsSpectral

variable {J : Type} [SmallCategory J] {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)}
  [Category.{u} D] (F : J ⥤ C ⥤ D)

/-- The diagrams of values of a diagram of functors, as a family over the nerve. -/
def diagramFamily : nerve (AsSmall.{u + 1} J) ⊗ (nerve C : SSet.{u + 1}) ⟶ nerve D where
  app _ := ↾fun x => (x.1 ⋙ AsSmall.down).prod' x.2 ⋙ Functor.uncurry.obj F
  naturality _ _ _ := rfl

/-- At an object of the diagram the family is the nerve of the functor there. -/
theorem diagramFamily_at_object (j : J) :
    lift (SSet.const (ComposableArrows.mk₀ ((AsSmall.up : J ⥤ AsSmall.{u + 1} J).obj j) :
        (nerve (AsSmall.{u + 1} J)) _⦋0⦌)) (𝟙 _) ≫ diagramFamily F = nerveMap (F.obj j) := by
  refine SSet.hom_ext fun n => ?_
  ext x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun a b g => ?_
  change (F.map (𝟙 j)).app (x.obj a) ≫ (F.obj j).map (x.map g) = _
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- At a parameter the family is the diagram of the values there. -/
theorem diagramFamily_at_parameter (X : C) :
    lift (𝟙 (nerve (AsSmall.{u + 1} J))) (SSet.const
        (ComposableArrows.mk₀ X : (nerve C : SSet.{u + 1}) _⦋0⦌)) ≫ diagramFamily F =
      nerveMap (AsSmall.down ⋙ F.flip.obj X ⋙ AsSmall.up) ≫ InfinityCat.nerveOfAsSmall D := by
  refine SSet.hom_ext fun n => ?_
  ext x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun a b g => ?_
  change (F.map (AsSmall.down.map (x.map g))).app X ≫ (F.obj _).map (𝟙 X) = _
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end LanglandsSpectral

end
