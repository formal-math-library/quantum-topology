import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The functor constant at the unit object

The functor that sends every object of a braided category to the unit object of another one is
braided monoidal, by the isomorphism `𝟙 ⊗ 𝟙 ≅ 𝟙`. Between preadditive categories it is additive
only if the unit object of the second one is zero.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions

variable (C : Type*) [Category* C] [MonoidalCategory C] (D : Type*) [Category* D]
  [MonoidalCategory D]

/-- The functor that sends every object to the unit object and every morphism to its identity. -/
abbrev constUnit : C ⥤ D := (Functor.const C).obj (𝟙_ D)

/-- The functor constant at the unit object is braided monoidal. -/
@[instance_reducible]
def braidedConstUnit [BraidedCategory C] [BraidedCategory D] : (constUnit C D).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ _
      μIso_hom_natural_left := fun _ _ => by simp
      μIso_hom_natural_right := fun _ _ => by simp
      associativity := fun _ _ _ => by simp [unitors_equal]
      left_unitality := fun _ => by simp
      right_unitality := fun _ => by simp [unitors_equal] }
  braided := fun _ _ => by
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = (β_ (𝟙_ D) (𝟙_ D)).hom ≫ (λ_ (𝟙_ D)).hom
    rw [Category.comp_id, braiding_leftUnitor, unitors_equal]

/-- The functor constant at the unit object is not additive, unless the unit object is zero. -/
theorem not_additive_constUnit [Preadditive C] [Preadditive D] (h : 𝟙 (𝟙_ D) ≠ 0) :
    ¬ (constUnit C D).Additive := fun _ =>
  h ((constUnit C D).map_zero (𝟙_ C) (𝟙_ C))

end FurtherNotions
