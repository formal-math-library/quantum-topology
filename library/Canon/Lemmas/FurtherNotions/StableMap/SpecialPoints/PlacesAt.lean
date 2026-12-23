import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Mathlib.Analysis.Complex.Basic

/-!
# The places at a point of a curve

The places of the function field of a curve whose centre is a given point are the branches of the
curve there.

## Main definitions

* `FurtherNotions.StableMap.placesAt`: the places at a point.
* `FurtherNotions.StableMap.IsNodalAt`: a point is smooth or a node.
* `FurtherNotions.StableMap.IsNodalCurve`: a proper integral curve without other singularities.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet IsLocalRing

noncomputable section

namespace FurtherNotions.StableMap

variable {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Spec (.of ℂ))

/-- The places at a point: their rings contain the functions that are regular at the point, and
their maximal ideals those that vanish there. -/
def placesAt (x : X) : letI := functionFieldAlgebra f; Set (Place ℂ X.functionField) :=
  letI := functionFieldAlgebra f
  {v | ∀ a : X.presheaf.stalk x, algebraMap _ X.functionField a ∈ v.ring ∧
    (a ∈ maximalIdeal (X.presheaf.stalk x) → algebraMap _ X.functionField a ∈ v.ring.nonunits)}

/-- A smooth point or a node: there are at most two places at the point, and a rational function
with the same value at these places is regular. -/
structure IsNodalAt (x : X) : Prop where
  encard_le : (placesAt f x).encard ≤ 2
  mem_range : letI := functionFieldAlgebra f; ∀ (z : X.functionField) (c : ℂ),
    (∀ v ∈ placesAt f x, z - algebraMap ℂ X.functionField c ∈ v.ring.nonunits) →
      z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range

/-- The nodes of an integral curve are the points with two places. -/
def nodes : Set X := {x | (placesAt f x).encard = 2}

/-- A proper integral curve whose closed points are smooth or nodes. -/
structure IsNodalCurve : Prop where
  isProper : IsProper f
  isClosed_singleton_iff (x : X) : IsClosed {x} ↔ x ≠ genericPoint X
  isNodalAt (x : X) : IsClosed {x} → IsNodalAt f x
  finite_nodes : (nodes f).Finite

end FurtherNotions.StableMap
