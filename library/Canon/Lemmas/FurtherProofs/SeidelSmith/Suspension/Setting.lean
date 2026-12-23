/-
A product with a pair of planes, over which a subset and a path of structures move.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.DiscCounts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.PuncturedPlane
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Shear

/-!
# The suspension

In the product of a manifold with two punctured planes one subset is the product with the real
axes.  The other one lies over the unit circles and moves with the point of the circles: over the
corner `(1, -1)` stands its position at the time one, over the other corners that at the time zero.
The structure covers multiplication by `i` on the planes.  The square of the Floer differential of
this pair, which is zero, compares the Floer complexes at the two times.

## Main definitions

* `SeidelSmith.bend`: the time over a pair of points of the planes.
* `SeidelSmith.restingSet L`, `SeidelSmith.movingSet F L`: the two subsets.
* `SeidelSmith.shearRegion U`: where the structures of the suspension may be sheared.
* `SeidelSmith.IsSuspension J O A`: the path `A` of structures on the product.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- Two copies of the punctured plane. -/
abbrev PlanePair : Type := puncturedPlane × puncturedPlane

/-- The position of a point of the plane between `-1`, where it is `-1/2`, and `1`, where it is
`1/2`. -/
def position (ζ : puncturedPlane) : ℝ := (ζ.1 0).re / (1 + ‖ζ.1 0‖ ^ 2)

/-- The time of the motion over a pair of points: it is one near the corner `(1, -1)` and zero
where the first point is near `-1` or the second one near `1`. -/
def bend (ζ : PlanePair) : ℝ :=
  Real.smoothTransition (2 * position ζ.1 + 1 / 2) *
    Real.smoothTransition (1 / 2 - 2 * position ζ.2)

/-- The pairs near which nothing moves. -/
def restRegion : Set PlanePair :=
  {ζ | position ζ.1 ≤ -1 / 4 ∨ 1 / 4 ≤ position ζ.2 ∨
    1 / 4 ≤ position ζ.1 ∧ position ζ.2 ≤ -1 / 4}

/-- The corners of a plane: `-1` and `1`. -/
def corner (b : Bool) : puncturedPlane := if b then rightCorner else leftCorner

/-- The corners of the pair of planes. -/
def corners (b : Bool × Bool) : PlanePair := (corner b.1, corner b.2)

variable {d : ℕ} {M : Type*}

/-- The first subset of the suspension. -/
def restingSet (L : Set M) : Set (M × PlanePair) := L ×ˢ (realLine ×ˢ realLine)

/-- The second subset of the suspension. -/
def movingSet (F : ℝ → M → M) (L : Set M) : Set (M × PlanePair) :=
  {p | p.2.1 ∈ unitCircle ∧ p.2.2 ∈ unitCircle ∧ p.1 ∈ F (bend p.2) '' L}

/-- The region of the suspension over the subset `U` where the structure may be sheared. -/
def shearRegion (U : Set M) : Set (M × PlanePair) := {p | p.1 ∈ U ∧ p.2 ∉ restRegion}

variable [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The path `A` of structures on the suspension covers multiplication by `i` on the planes, is
`J r` on the fibres over the time `r`, and is their product off `O`. -/
abbrev IsSuspension (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (O : Set (M × PlanePair))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)) : Prop :=
  IsSheared (fun ζ : PlanePair => J (bend ζ)) O A

end SeidelSmith
