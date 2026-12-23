/-
Local cocycles changed at the crossings of a wall.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Walls

A closed set off which a map to the circle has a logarithm, and near which it has another one, is
a wall with two sides, however wild it is.  A local cocycle with values in a group can be changed
by an element at each crossing of the wall.

## Main definitions

* `FurtherProofs.ContactClass.DualCore.IsWall`: walls.
* `FurtherProofs.ContactClass.DualCore.wallTwist`: the changed cocycle.
-/

open scoped Real
open Set

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

variable {X G : Type*} [TopologicalSpace X] [Group G]

/-- The closed set `A` is a *wall* for the map `u` to the circle: `u` has the logarithm `L` off `A`
and the logarithm `Λ` on the neighbourhood `N`; on the wall both are the same. -/
structure IsWall (u : X → Circle) (A N : Set X) (Λ L : X → ℝ) : Prop where
  continuous : Continuous u
  isClosed : IsClosed A
  isOpen : IsOpen N
  subset : A ⊆ N
  near : ContinuousOn Λ N ∧ ∀ x ∈ N, Circle.exp (Λ x) = u x
  off : ContinuousOn L Aᶜ ∧ ∀ x ∉ A, Circle.exp (L x) = u x
  eqOn : EqOn Λ L A

/-- The side of a wall on which a point near it lies: an integer, zero on the wall. -/
def wallSide (Λ L : X → ℝ) (x : X) : ℤ := round ((Λ x - L x) / (2 * π))

open Classical in
/-- The cocycle `φ` changed by the values of `a` at the crossings of a wall. -/
def wallTwist (φ : X → X → G) (N : Set X) (Λ L : X → ℝ) (a : X → G) (x y : X) : G :=
  if x ∈ N ∧ y ∈ N then a x ^ wallSide Λ L x * φ x y * (a y ^ wallSide Λ L y)⁻¹ else φ x y

end FurtherProofs.ContactClass.DualCore

end
