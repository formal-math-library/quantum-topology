import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# The nerve of a category, read in an equivalent small category

A category with objects in `Type u` and morphisms in `Type v` and the small category of the same
objects and morphisms in `Type (max u v)` have the same nerve.

## Main definitions

* `InfinityCat.nerveToAsSmall`, `InfinityCat.nerveOfAsSmall`: the two inverse maps.
-/

universe v u

open CategoryTheory SSet

namespace InfinityCat

variable (C : Type u) [Category.{v} C]

/-- A chain, read in the small category. -/
def nerveToAsSmall : nerve C ⟶ nerve (AsSmall.{max u v} C) where
  app _ := ↾fun F => F ⋙ AsSmall.up

/-- A chain in the small category, read in the category. -/
def nerveOfAsSmall : nerve (AsSmall.{max u v} C) ⟶ nerve C where
  app _ := ↾fun F => F ⋙ AsSmall.down

/-- Reading the nerve in the small category is an isomorphism. -/
instance isIso_nerveToAsSmall : IsIso (nerveToAsSmall C) :=
  ⟨⟨nerveOfAsSmall C, rfl, rfl⟩⟩

end InfinityCat
