/-
Slopes of left orders on tori, and extensions of orders with given slopes.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderedAmalgam
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Slopes of left orders

A left order on a group restricts to a preorder on the group of each torus that is mapped to it.
There is a line in the plane of the torus whose two sides are not mixed by the order: its slope is
the slope of the order.

## Main definitions

* `GraphManifold.side`: one side of the line of a slope.
* `GraphManifold.IsConeSlope`: the slope of a left order along a torus.
* `GraphManifold.HasExtension`: the orders of some tori with given slopes extend to a group.
-/

open Function
open scoped OnePoint Pointwise

namespace FurtherProofs.GraphManifold

/-- The elements of the group of a torus on one side of the line of slope `s`: those at which the
functional with the values `t` and `1` at the basis is positive if `s` is the number `t`, and those
at which the one with the values `1` and `0` is positive if `s` is the point at infinity. -/
def side : OnePoint ℝ → Set Lattice
  | ∞ => {v | 0 < v.toAdd 0}
  | (t : ℝ) => {v | 0 < v.toAdd 0 * t + v.toAdd 1}

/-- The element `v` of the group of a torus lies on the line of the slope `s`, which is not the
fibre. -/
def IsOnLine (v : Lattice) (s : OnePoint ℝ) : Prop :=
  ∃ t : ℝ, s = t ∧ v.toAdd 0 * t + v.toAdd 1 = 0

/-- The left order with the positive cone `P` has the slope `s` along the map `ψ` from the group of
a torus: on one side of the line all elements are at least `1`, or all are at most `1`. -/
def IsConeSlope {G : Type*} [Group G] (P : Set G) (ψ : Lattice →* G) (s : OnePoint ℝ) : Prop :=
  (∀ v ∈ side s, (ψ v)⁻¹ ∉ P) ∨ ∀ v ∈ side s, ψ v ∉ P

/-- The maps `ψ i` from the groups of tori to `W` are injective, and each left order of one of these
groups with the slope `s i` extends to `W` so that the members of the peripheral structure `𝒩` have
one sign; both sides of the lines of the slopes `s j` are among them. -/
structure HasExtension {ι : Type*} {W : Type*} [Group W] (ψ : ι → Lattice →* W)
    (s : ι → OnePoint ℝ) (𝒩 : Set (Set W)) : Prop where
  isPeripheral : IsPeripheral 𝒩
  injective : ∀ i, Injective (ψ i)
  mem : ∀ i, ψ i '' side (s i) ∈ 𝒩
  inv_mem : ∀ i, (ψ i '' side (s i))⁻¹ ∈ 𝒩
  conesExtend : ∀ i, ConesExtend (ψ i) (side (s i)) 𝒩

end FurtherProofs.GraphManifold
