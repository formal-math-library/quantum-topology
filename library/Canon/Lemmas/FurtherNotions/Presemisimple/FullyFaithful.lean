/-
Fully faithful left adjoints in a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Linear.Additive
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Fully faithful left adjoints in a bicategory

* `FurtherNotions.Presemisimple.isIso_unit`: the unit of an adjunction whose left adjoint is a fully
  faithful 1-morphism is invertible.
-/

namespace FurtherNotions.Presemisimple

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- The unit of an adjunction in a bicategory is invertible when composition with the left adjoint
is fully faithful on the 1-endomorphisms of its source. -/
theorem isIso_unit (adj : f ⊣ g) [(postcomp a f).Full] [(postcomp a f).Faithful] :
    IsIso adj.unit := by
  obtain ⟨θ, hθ⟩ := (postcomp a f).map_surjective (X := f ≫ g) (Y := 𝟙 a)
    ((α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom ≫ (λ_ f).inv)
  have hθ : θ ▷ f = (α_ f g f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom ≫ (λ_ f).inv := hθ
  refine ⟨θ, (postcomp a f).map_injective ?_, ?_⟩
  · have h := adj.left_triangle
    change (adj.unit ≫ θ) ▷ f = 𝟙 (𝟙 a) ▷ f
    calc (adj.unit ≫ θ) ▷ f = leftZigzag adj.unit adj.counit ≫ (ρ_ f).hom ≫ (λ_ f).inv := by
          rw [comp_whiskerRight, hθ]; bicategory
      _ = 𝟙 (𝟙 a) ▷ f := by rw [h]; simp
  · calc θ ≫ adj.unit = 𝟙 _ ⊗≫ (θ ▷ 𝟙 a ≫ 𝟙 a ◁ adj.unit) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ f ◁ g ◁ adj.unit ⊗≫ (θ ▷ f) ▷ g ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ f ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by rw [hθ]; bicategory
      _ = 𝟙 _ := by rw [adj.right_triangle]; bicategory

end FurtherNotions.Presemisimple
