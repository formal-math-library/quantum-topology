import Canon.Lemmas.IntegralTransform.ProjectionFormula
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite

/-!
# The enveloping algebra of a sheaf theory on a product

For a braided strong monoidal sheaf theory the exterior product `F X ⊗ F Z ≅ F (X ⊗ Z)` is
multiplicative for the pointwise products.  For `Z = X` it carries the action of `F X ⊗ F X` on
`F X` by multiplication on both sides to the action of `F (X ⊗ X)` through pullback along the
diagonal.  This is the identification under which the trace and the centre of `F X` are computed
relative to `X ⊗ X`, hence on the fibre product of the diagonal with itself.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidedCategory Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S] [BraidedCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [BraidedCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Braided]

/-- The exterior product is multiplicative: the product of two exterior products is the exterior
product of the products. -/
theorem product_box (X Z : S) :
    tensorμ (F.obj (op X)) (F.obj (op Z)) (F.obj (op X)) (F.obj (op Z)) ≫
      (product F X ⊗ₘ product F Z) ≫ (box F X Z).hom =
    ((box F X Z).hom ⊗ₘ (box F X Z).hom) ≫ product F (X ⊗ Z) := by
  open Functor.LaxMonoidal in
  have h := tensorμ_comp_μ_tensorHom_μ_comp_μ F (op X) (op Z) (op X) (op Z)
  simp only [product, Functor.Monoidal.μIso_hom, ← tensorHom_comp_tensorHom, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural]
  refine ((Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).trans h)))).trans ?_
  simp only [Category.assoc]
  simp only [← F.map_comp]
  congr 3
  apply Quiver.Hom.unop_inj
  simp only [unop_comp, unop_tensorμ, Quiver.Hom.unop_op, unop_tensorHom]
  change (lift (𝟙 X) (𝟙 X) ⊗ₘ lift (𝟙 Z) (𝟙 Z)) ≫ tensorμ X X Z Z =
    (lift (𝟙 (X ⊗ Z)) (𝟙 (X ⊗ Z)) : (X ⊗ Z) ⟶ (X ⊗ Z) ⊗ (X ⊗ Z))
  ext <;> simp [tensorμ_fst, tensorμ_snd]

/-- Multiplying on both sides is acting through the exterior product and pullback along the
diagonal. -/
theorem product_two_sided (X : S) :
    product F X ▷ F.obj (op X) ≫ product F X =
      (box F X X).hom ▷ F.obj (op X) ≫ F.map (lift (𝟙 X) (𝟙 X)).op ▷ F.obj (op X) ≫
        product F X := by
  rw [← Category.assoc, ← comp_whiskerRight, ← product]

/-- Pullback along the diagonal is multiplicative on exterior products. -/
theorem product_diagonal (X : S) :
    ((box F X X).hom ⊗ₘ (box F X X).hom) ≫ product F (X ⊗ X) ≫
        F.map (lift (𝟙 X) (𝟙 X)).op =
      (product F X ⊗ₘ product F X) ≫ product F X := by
  rw [product_pull, tensorHom_comp_tensorHom_assoc]
  rfl

end IntegralTransform
