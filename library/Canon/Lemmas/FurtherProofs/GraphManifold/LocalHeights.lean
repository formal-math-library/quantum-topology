/-
Taut foliations of codimension one, given by functions near the points.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Canon.Lemmas.FurtherProofs.GraphManifold.CollaredUnion
import Canon.Lemmas.FurtherProofs.GraphManifold.SameOrder
import Mathlib.Algebra.Order.Group.End
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Taut foliations by local heights

A co-oriented foliation of codimension one is given by functions near the points of the space, whose
level sets are the leaves.  Only the order of the values of such a height matters, so heights can be
glued without further choices, and on a torus they come from a function on the plane that commutes
with an action of the lattice on the line.

## Main definitions

* `IsTautFoliation H E`: the heights `H` define a taut foliation of the complement of `E`.
* `IsProductNear H a h E`: near the part `a` of the boundary it is the product with heights `h`.
* `torusHeights f`: the heights on the torus that come from the function `f` on the plane.
* `IsTorusFunction ρ v f`: the function `f` commutes with the action `ρ` of the lattice and is
  increasing in the direction `v`.
-/

open Topology Set Real

noncomputable section

namespace FurtherProofs.GraphManifold

variable {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]

/-! ### Taut foliations -/

/-- Near the point `x` the heights `H` are, up to their scales, the last coordinate of a chart. -/
def IsFoliatedAt (H : X → X → ℝ) (x : X) : Prop :=
  ∃ e : OpenPartialHomeomorph X (ℂ × ℝ), x ∈ e.source ∧
    ∀ y ∈ e.source, SameOrder y (fun z => (e z).2) (H y)

/-- The set `S` is a connected part of a leaf. -/
structure IsLeafSet (H : X → X → ℝ) (S : Set X) : Prop where
  isPreconnected : IsPreconnected S
  eventually_eq : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, H x y = H x x

/-- The closed curve `γ` crosses the leaves upwards. -/
structure IsUpCurve (H : X → X → ℝ) (γ : ℝ → X) : Prop where
  continuous : Continuous γ
  periodic : Function.Periodic γ 1
  sameOrder : ∀ t, SameOrder t (H (γ t) ∘ γ) id

/-- Outside `E` the leaf through `x` meets a closed curve that crosses the leaves upwards. -/
def IsTautAt (H : X → X → ℝ) (E : Set X) (x : X) : Prop :=
  ∃ S γ, IsLeafSet H S ∧ IsUpCurve H γ ∧ x ∈ S ∧ (∃ t, γ t ∈ S) ∧ Disjoint S E ∧
    Disjoint (range γ) E

/-- The heights `H` define a taut foliation of codimension one of the complement of `E`. -/
def IsTautFoliation (H : X → X → ℝ) (E : Set X) : Prop :=
  ∀ x ∉ E, IsFoliatedAt H x ∧ IsTautAt H E x

/-- The subspace `a` has an open collar outside `E` on which the heights `H` are those of the
product with the heights `h`. -/
def IsProductNear (H : X → X → ℝ) (a : N → X) (h : N → N → ℝ) (E : Set X) : Prop :=
  ∃ c : N × CollarHeight → X, IsOpenEmbedding c ∧ (∀ y, c (y, .zero) = a y) ∧
    Disjoint (range c) E ∧
      ∀ y r, r ≠ .zero → SameOrder (y, r) (H (c (y, r)) ∘ c) (h y ∘ Prod.fst)

/-! ### The torus -/

/-- The point of the torus with the angles `z`, in turns. -/
def torusOfAngles (z : Fin 2 → ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * z 0), Circle.exp (2 * π * z 1))

/-- The angle of the point `v` of the circle, in turns, that depends continuously on `v` near
`u`. -/
def angleNear (u v : Circle) : ℝ :=
  (Complex.arg u + Complex.arg (v / u : Circle)) / (2 * π)

/-- The angles of the point `y` of the torus, in turns, that depend continuously on `y` near
`x`. -/
def anglesNear (x y : Circle × Circle) : Fin 2 → ℝ :=
  ![angleNear x.1 y.1, angleNear x.2 y.2]

/-- The heights on the torus that come from the function `f` on the plane. -/
def torusHeights (f : (Fin 2 → ℝ) → ℝ) (x y : Circle × Circle) : ℝ :=
  f (anglesNear x y)

/-- The function `f` on the plane is continuous, commutes with the action `ρ` of the lattice on the
line and is strictly increasing in the direction of the lattice point `v`. -/
structure IsTorusFunction (ρ : Lattice →* (ℝ ≃o ℝ)) (v : Fin 2 → ℤ) (f : (Fin 2 → ℝ) → ℝ) :
    Prop where
  continuous : Continuous f
  map_add : ∀ z n, f (z + fun i => (n i : ℝ)) = ρ (.ofAdd n) (f z)
  strictMono : ∀ z, StrictMono fun r : ℝ => f (z + r • fun i => (v i : ℝ))

end FurtherProofs.GraphManifold
