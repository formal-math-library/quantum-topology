/-
The colours of a straight tetrahedron.
-/
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Fin.VecNotation

/-!
# Straight tetrahedra

A tetrahedron is straight when a strand enters it by its last face and leaves it by its first one,
and its other faces have no strand.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.straightColours`: the colours of a straight tetrahedron.
* `FurtherTheorems.GeneralisedOrbifolds.straightCoupon`: its coupon.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The colours of a straight tetrahedron** with the strand `Y`. -/
def straightColours (Y : C) : Fin 4 → C :=
  ![Y, 𝟙_ C, 𝟙_ C, Y]

/-- The coupon of a straight tetrahedron, of either sign. -/
abbrev straightCoupon (Y : C) : Arrow C :=
  Arrow.mk (𝟙 (𝟙_ C ⊗ Y))

end FurtherTheorems.GeneralisedOrbifolds
