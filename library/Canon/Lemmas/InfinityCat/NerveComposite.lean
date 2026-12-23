import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Nerves of composite functors

The nerve of a composite functor is the composite of the nerves.  It is stated for variable
categories: between categories made by long constructions the comparison of the two sides by
definition takes long.

## Main results

* `InfinityCat.nerveMap_comp`.
-/

universe v u

open CategoryTheory

namespace InfinityCat

/-- The nerve of a composite functor. -/
@[reassoc]
theorem nerveMap_comp {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    (F : A ⥤ B) (G : B ⥤ C) : nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G :=
  rfl

end InfinityCat
