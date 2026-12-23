/-
Slopes of actions of the groups of tori on leaf orders.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPairs
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderExtension

/-!
# Slopes of actions on leaf orders

The group of an incompressible torus acts on the leaves of a taut foliation in the universal cover.
It keeps a line of leaves, or some of its elements alternate.  In both cases there is a line in the
plane of the torus such that the elements on one side of it all move the leaves in the same way.

## Main definitions

* `GraphManifold.IsLeafSlope`: the slope of an action of the group of a torus.
* `GraphManifold.IsVertical`: a torus along which the fibre has this slope.
-/

open FurtherProofs.GraphManifold.LeafOrder

namespace FurtherProofs.GraphManifold

universe u

variable {L : Type u} [PartialOrder L]

/-- The action `ρ` of the group of a torus has the slope `s`: it keeps a line, which the elements on
one side of `s` all move upwards or all move downwards, or these elements alternate. -/
def IsLeafSlope (ρ : Lattice →* (L ≃o L)) (s : OnePoint ℝ) : Prop :=
  (∃ J : Set L, IsLine J ∧ (∀ v x, ρ v x ∈ J ↔ x ∈ J) ∧
    ((∀ v ∈ side s, ∀ x ∈ J, x < ρ v x) ∨ ∀ v ∈ side s, ∀ x ∈ J, ρ v x < x)) ∨
  ∀ v ∈ side s, Alternates (ρ v)

/-- The automorphism `c`, which commutes with `h`, moves a fixed point of `h` along a line, or it
alternates: if `c` is a boundary curve and `h` the fibre, then the slope of the torus is the
fibre. -/
def IsVertical (h c : L ≃o L) : Prop :=
  (∃ x, h x = x ∧ (x < c x ∨ c x < x)) ∨ Alternates c

end FurtherProofs.GraphManifold
