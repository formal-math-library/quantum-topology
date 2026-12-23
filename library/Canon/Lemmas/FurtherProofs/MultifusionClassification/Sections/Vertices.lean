import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Cylinder

/-!
# Equivariant functors on the simplices of cylinders

Equivariant functors from `Q` to `V` have values at the first vertices of the simplices of the
nerve of `Q`, and strings of them at the simplices of the cylinders on it.

## Main definitions

* `cylinderFunctors θ Z`: the equivariant functors on the simplices of the cylinders on `Z`.
* `evalVertices τ θ`: the values of strings of equivariant functors at first vertices.
-/

universe v w

open CategoryTheory Simplicial Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Q V : Type w} [Category.{v} Q] [Category.{v} V] (τ : IdInvolution Q)
  (θ : IdInvolution V)

/-- The equivariant functors on the simplices of the cylinders on a superspace. -/
noncomputable abbrev cylinderFunctors (Z : Superspace.{max w v}) :
    SimplexCategoryᵒᵖ ⥤ SSet.{max w v} :=
  (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj Z) ⋙ simplices).op ⋙ functorSpace θ

/-- The values of a string of functors at the first vertices of simplices. -/
noncomputable abbrev vertexValue {n : SimplexCategory}
    (F : ComposableArrows (EquivariantFunctor τ θ) n.len) :
    Simplices ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n) ⥤ V :=
  Functor.prod' (firstVertex τ n) (baseVertex _ n ⋙ F ⋙ ObjectProperty.ι _) ⋙
    evaluationUncurried Q V

/-- The values of a string of equivariant functors are equivariant. -/
theorem vertexValue_map_involution {n : SimplexCategory}
    (F : ComposableArrows (EquivariantFunctor τ θ) n.len)
    (x : Simplices ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n)) :
    (vertexValue τ θ F).map ((simplicesInvolution _).app x) =
      θ.app ((vertexValue τ θ F).obj x) :=
  (congrArg₂ (· ≫ ·) ((congrArg (F.obj _).obj.map (firstVertex_map_involution τ n x)).trans
    ((F.obj _).property _)) (congrArg (fun f => f.hom.app _) (F.map_id _))).trans
      (Category.comp_id _)

/-- Strings of equivariant functors are evaluated at the first vertices of simplices. -/
noncomputable def evalVertices :
    (nerve (EquivariantFunctor τ θ) : SSet.{max w v}) ⟶
      (cylinderFunctors θ τ.superspace).flip.obj (op ⦋0⦌) where
  app n := ↾fun F => ComposableArrows.mk₀ ⟨vertexValue τ θ F, vertexValue_map_involution τ θ F⟩
  naturality m n f := by
    ext F
    exact ComposableArrows.ext₀ rfl

end FurtherProofs.MultifusionClassification
