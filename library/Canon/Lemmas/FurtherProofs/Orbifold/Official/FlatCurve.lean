/-
Subsets of codimension two which are flat near a point.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Flat subsets of codimension two

The curve or surface of a marking is dual to the second Stiefel-Whitney class of the bundle.  Near
its points off the singular set it is a subspace of codimension two in some coordinates.

## Main definition

* `FurtherProofs.Orbifold.Official.IsFlatAt w m`: near the point `m` the set `w` is flat.
-/

open scoped Topology

namespace FurtherProofs.Orbifold.Official

/-- Near the point `m` the set `w` is flat of codimension two: in some coordinates it is where one
complex coordinate is zero. -/
def IsFlatAt {M : Type*} [TopologicalSpace M] (w : Set M) (m : M) : Prop :=
  ∃ (k : ℕ) (φ : OpenPartialHomeomorph M (ℂ × EuclideanSpace ℝ (Fin k))), m ∈ φ.source ∧
    ∀ y ∈ φ.source, y ∈ w ↔ (φ y).1 = 0

end FurtherProofs.Orbifold.Official
