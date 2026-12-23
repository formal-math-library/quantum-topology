/-
Complex linear categories with conjugate scalars.
-/
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Complex.Basic

/-!
# The complex conjugate of a complex linear category

* `FurtherTheory.ConjugateScalars B`: the complex linear category `B` in which a number multiplies
  morphisms by its complex conjugate.
* `FurtherTheory.conjugation B`: complex conjugation, the functor from it to `B` that changes
  neither objects nor morphisms. It is additive, braided and an equivalence, and it turns scalars
  into their conjugates, so that it is not linear unless `B` is zero.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory

universe v u

/-- The type of objects of the category `B` with conjugate scalars. -/
def ConjugateScalars (B : Type u) : Type u := B

variable (B : Type u) [Category.{v} B]

instance : Category.{v} (ConjugateScalars B) := inferInstanceAs (Category.{v} B)

instance [Preadditive B] : Preadditive (ConjugateScalars B) := inferInstanceAs (Preadditive B)

/-- A complex number multiplies a morphism by its conjugate. -/
instance [Preadditive B] [Linear ℂ B] : Linear ℂ (ConjugateScalars B) where
  homModule (X Y : B) := Module.compHom (X ⟶ Y) (starRingEnd ℂ)
  smul_comp (X Y Z : B) r f g := Linear.smul_comp X Y Z (starRingEnd ℂ r) f g
  comp_smul (X Y Z : B) f r g := Linear.comp_smul X Y Z f (starRingEnd ℂ r) g

instance [MonoidalCategory B] : MonoidalCategory (ConjugateScalars B) :=
  inferInstanceAs (MonoidalCategory B)

instance [MonoidalCategory B] [BraidedCategory B] : BraidedCategory (ConjugateScalars B) :=
  inferInstanceAs (BraidedCategory B)

/-- Complex conjugation: the functor from the category with conjugate scalars that changes neither
objects nor morphisms. -/
def conjugation : ConjugateScalars B ⥤ B := 𝟭 B

/-- Complex conjugation turns scalars into their conjugates. -/
theorem conjugation_map_smul [Preadditive B] [Linear ℂ B] {X Y : ConjugateScalars B} (r : ℂ)
    (f : X ⟶ Y) : (conjugation B).map (r • f) = starRingEnd ℂ r • (conjugation B).map f :=
  rfl

/-- Complex conjugation is additive. -/
instance [Preadditive B] : (conjugation B).Additive :=
  inferInstanceAs (𝟭 B).Additive

/-- Complex conjugation is an equivalence. -/
instance : (conjugation B).IsEquivalence :=
  inferInstanceAs (𝟭 B).IsEquivalence

/-- Complex conjugation is braided. -/
instance [MonoidalCategory B] [BraidedCategory B] : (conjugation B).Braided :=
  inferInstanceAs (𝟭 B).Braided

end FurtherTheory

end
