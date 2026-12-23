/-
The value of a twisted half-braiding at the unit object.
-/
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The value of a twisted half-braiding at the unit object

Let `T` be a monoidal endofunctor of a monoidal category. Isomorphisms `X ⊗ Y ≅ T Y ⊗ X` that are
natural in `Y` and compatible with the tensor product are compatible with the unit object.
-/

universe v u

namespace Published2.TwistedHalfBraiding

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Isomorphisms `X ⊗ Y ≅ T Y ⊗ X` that are natural in `Y` and compatible with the tensor product
have the value `X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X ≅ T 𝟙 ⊗ X` at the unit object. -/
theorem app_tensorUnit (T : C ⥤ C) [T.Monoidal] {X : C} (β : tensorLeft X ≅ T ⋙ tensorRight X)
    (h : ∀ Y Z : C, β.hom.app (Y ⊗ Z) =
      (α_ X Y Z).inv ≫ β.hom.app Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ β.hom.app Z ≫
        (α_ (T.obj Y) (T.obj Z) X).inv ≫ μ T Y Z ▷ X) :
    β.hom.app (𝟙_ C) = (ρ_ X).hom ≫ (λ_ X).inv ≫ ε T ▷ X := by
  let b : X ⊗ 𝟙_ C ≅ T.obj (𝟙_ C) ⊗ X := β.app (𝟙_ C)
  have hn : X ◁ (λ_ (𝟙_ C)).hom ≫ b.hom =
      β.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ T.map (λ_ (𝟙_ C)).hom ▷ X := β.hom.naturality (λ_ (𝟙_ C)).hom
  have hu : μ T (𝟙_ C) (𝟙_ C) ≫ T.map (λ_ (𝟙_ C)).hom =
      η T ▷ T.obj (𝟙_ C) ≫ (λ_ (T.obj (𝟙_ C))).hom := by
    simp [← comp_whiskerRight_assoc]
  have hb : β.hom.app (𝟙_ C ⊗ 𝟙_ C) = (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ b.hom ▷ 𝟙_ C ≫
      (α_ (T.obj (𝟙_ C)) X (𝟙_ C)).hom ≫ T.obj (𝟙_ C) ◁ b.hom ≫
        (α_ (T.obj (𝟙_ C)) (T.obj (𝟙_ C)) X).inv ≫ μ T (𝟙_ C) (𝟙_ C) ▷ X := h _ _
  have key : X ◁ (λ_ (𝟙_ C)).hom ≫ b.hom =
      ((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (b.hom ≫ η T ▷ X ≫ (λ_ X).hom) ▷ 𝟙_ C) ≫ b.hom := by
    rw [hn, hb]
    simp only [Category.assoc, ← comp_whiskerRight, hu]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
    monoidal
  have h1 : (b.hom ≫ η T ▷ X ≫ (λ_ X).hom) ▷ 𝟙_ C = (ρ_ X).hom ▷ 𝟙_ C := by
    rw [← cancel_epi (α_ X (𝟙_ C) (𝟙_ C)).inv, ← (cancel_mono b.hom).1 key]
    monoidal
  have h2 : b.hom ≫ η T ▷ X ≫ (λ_ X).hom = (ρ_ X).hom := by
    rw [whiskerRight_id, whiskerRight_id] at h1
    exact (cancel_mono (ρ_ X).inv).1 ((cancel_epi (ρ_ (X ⊗ 𝟙_ C)).hom).1 h1)
  change b.hom = _
  rw [← h2]
  simp [← comp_whiskerRight]

end Published2.TwistedHalfBraiding
