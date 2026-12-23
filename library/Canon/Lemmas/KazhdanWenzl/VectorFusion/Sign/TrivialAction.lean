import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal

/-!
# The trivial action of a monoid

Every object of a category `C` carries the trivial action of a monoid `G`. This is a functor from
`C` to `Action C G`, braided when `C` is braided, and forgetting the action gives back the object.

## Main definitions

* `Action.trivialFunctor C G`: the functor.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace Action

variable (C : Type u) [Category.{v} C] (G : Type w) [Monoid G]

/-- The functor that gives every object the trivial action of `G`. -/
@[simps]
def trivialFunctor : C ⥤ Action C G where
  obj X := trivial G X
  map f := ⟨f, fun _ => (Category.id_comp f).trans (Category.comp_id f).symm⟩

instance : (trivialFunctor C G).Faithful where
  map_injective h := congrArg Hom.hom h

instance [HasFiniteLimits C] : PreservesFiniteLimits (trivialFunctor C G) where
  preservesFiniteLimits J _ _ := preservesLimitsOfShape_of_preserves _
    (inferInstanceAs (PreservesLimitsOfShape J (𝟭 C)))

instance [HasFiniteColimits C] : PreservesFiniteColimits (trivialFunctor C G) where
  preservesFiniteColimits J _ _ := preservesColimitsOfShape_of_preserves _
    (inferInstanceAs (PreservesColimitsOfShape J (𝟭 C)))

instance [Preadditive C] : (trivialFunctor C G).Additive where

instance {R : Type*} [Semiring R] [Preadditive C] [Linear R C] :
    (trivialFunctor C G).Linear R where

variable [MonoidalCategory C]

instance : (trivialFunctor C G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := mkIso (Iso.refl _)
      μIso := fun X Y => mkIso (Iso.refl _) fun _ => by
        change (𝟙 X ⊗ₘ 𝟙 Y) ≫ 𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y) ≫ 𝟙 (X ⊗ Y)
        rw [id_tensorHom_id]
      μIso_hom_natural_left := fun f X =>
        Hom.ext ((Category.comp_id (f ▷ X)).trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun X f =>
        Hom.ext ((Category.comp_id (X ◁ f)).trans (Category.id_comp _).symm)
      associativity := fun X Y Z => Hom.ext (by
        simp only [comp_hom, associator_hom_hom, whiskerRight_hom, whiskerLeft_hom]
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
        simp)
      left_unitality := fun X => Hom.ext (by
        simp only [comp_hom, leftUnitor_hom_hom, whiskerRight_hom]
        change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
        simp)
      right_unitality := fun X => Hom.ext (by
        simp only [comp_hom, rightUnitor_hom_hom, whiskerLeft_hom]
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
        simp) }

instance [BraidedCategory C] : (trivialFunctor C G).Braided where
  braided X Y := Hom.ext ((Category.id_comp (β_ X Y).hom).trans (Category.comp_id _).symm)

end Action
