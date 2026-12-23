/-
Braided monoidal functors given by comparisons of the tensor products.
-/
import Canon.Lemmas.Published5.MonoidalExt
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided monoidal functors given by comparisons

A functor between braided monoidal categories with isomorphisms that compare the units and the
tensor products is braided monoidal once these are natural and compatible with the associators, the
right unitors and the braidings. The comparisons of the tensor products determine the structure.

## Main definitions

* `FurtherNotions.braidedOfComparisons`: the structure given by the comparisons.

## Main results

* `FurtherNotions.braided_ext`: it is determined by those of the tensor products.
-/

namespace FurtherNotions

open CategoryTheory MonoidalCategory

variable {C C' : Type*} [Category* C] [Category* C'] [MonoidalCategory C] [MonoidalCategory C']
  [BraidedCategory C] [BraidedCategory C'] {J : C ⥤ C'}

/-- **A braided monoidal structure on a functor is determined by the comparisons of tensor
products.** -/
theorem braided_ext (F F' : J.Braided)
    (h : ∀ X Y, F.toMonoidal.toLaxMonoidal.μ X Y = F'.toMonoidal.toLaxMonoidal.μ X Y) : F = F' := by
  have h' : F.toMonoidal = F'.toMonoidal := Published5.monoidal_ext h
  obtain ⟨_⟩ := F
  obtain ⟨_⟩ := F'
  cases h'
  rfl

/-- A functor is braided monoidal through comparisons of the units and of the tensor products. -/
@[instance_reducible]
def braidedOfComparisons (u : 𝟙_ C' ≅ J.obj (𝟙_ C))
    (κ : ∀ X Y : C, J.obj X ⊗ J.obj Y ≅ J.obj (X ⊗ Y))
    (natural : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (J.map f ⊗ₘ J.map g) ≫ (κ X' Y').hom = (κ X Y).hom ≫ J.map (f ⊗ₘ g))
    (associativity : ∀ X Y Z : C,
      ((κ X Y).hom ⊗ₘ 𝟙 (J.obj Z)) ≫ (κ (X ⊗ Y) Z).hom ≫ J.map (α_ X Y Z).hom =
        (α_ _ _ _).hom ≫ (𝟙 (J.obj X) ⊗ₘ (κ Y Z).hom) ≫ (κ X (Y ⊗ Z)).hom)
    (unitality : ∀ X : C, (𝟙 (J.obj X) ⊗ₘ u.hom) ≫ (κ X (𝟙_ C)).hom ≫ J.map (ρ_ X).hom = (ρ_ _).hom)
    (braided : ∀ X Y : C, (κ X Y).hom ≫ J.map (β_ X Y).hom = (β_ _ _).hom ≫ (κ Y X).hom) :
    J.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := u
      μIso := κ
      μIso_hom_natural_left f X := by simpa using natural f (𝟙 X)
      μIso_hom_natural_right X f := by simpa using natural (𝟙 X) f
      associativity X Y Z := by simpa using associativity X Y Z
      right_unitality X := by simpa using (unitality X).symm
      left_unitality X := by
        rw [← braiding_rightUnitor, ← braiding_rightUnitor, J.map_comp,
          ← Category.assoc (κ _ _).hom, braided, Category.assoc,
          BraidedCategory.braiding_naturality_left_assoc]
        exact congrArg _ (by simpa using (unitality X).symm) }
  braided := braided

end FurtherNotions
