/-
The tree of tori of a part of a closed manifold, and that of the manifold.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# The sides of the tori of a part

A part of a closed manifold is cut along tori, and the manifold is cut along these tori and further
ones.  Every edge of the tree of the part is an edge of the tree of the manifold.  Its ends are the
pieces of the manifold next to the torus.  The pieces of the manifold cut along the tori of the part
alone are the regions.  Different vertices of the tree of the part lie in different regions.

## Main definitions

* `UniversalPairing.IsSideMap`: the map of the edges, and the regions.

This file contains auxiliary definitions only.
-/

open MulAction

namespace UniversalPairing

variable {G Γ V U Q : Type*} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]

/-- **The tree `T` of a part and the tree `R` of a closed manifold** which is cut along the tori of
the part and further ones.  The edge from `a` to `b` in `T` runs from `u a b` to `u b a` in `R`.
The region of a vertex of `R` is given by `κ`, and that of a vertex of `T` by `r`. -/
structure IsSideMap (f : G →* Γ) (T : SimpleGraph V) (R : SimpleGraph U) (u : V → V → U)
    (r : V → Q) (κ : U → Q) : Prop where
  adj {a b : V} : T.Adj a b → R.Adj (u a b) (u b a)
  smul_side (x : G) {a b : V} : T.Adj a b → u (x • a) (x • b) = f x • u a b
  stabilizer_eq {a b : V} : T.Adj a b → stabilizer Γ (u a b) ⊓ stabilizer Γ (u b a) =
    (stabilizer G a ⊓ stabilizer G b).map f
  /-- Different edges have different images. -/
  eq_of_side_eq {a b c d : V} : T.Adj a b → T.Adj c d → u a b = u c d → u b a = u d c → a = c
  smul_region (g : Γ) (x : U) : κ (g • x) = g • κ x
  region_side {a b : V} : T.Adj a b → κ (u a b) = r a
  region_ne {a b : V} : T.Adj a b → r a ≠ r b
  /-- What lies between two vertices of a region belongs to the region. -/
  region_eq_of_between {x y z : U} : κ x = κ y → R.dist x z + R.dist z y = R.dist x y → κ z = κ x

end UniversalPairing
