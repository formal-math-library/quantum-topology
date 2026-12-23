/-
Discs near two discs of which one has moved off, or near one disc.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction

/-!
# Discs near two discs of which one has moved off

A set of discs that is not invariant under translations has ends where it is close to two
consecutive discs, one of which stays where it is while the other one moves off.  If it is not
closed, it also has ends at the discs of its boundary.

## Main definitions

* `SeidelSmith.laterDiscs`, `SeidelSmith.earlierDiscs`: the neighbourhoods of the two kinds of ends.
* `SeidelSmith.nearDiscs`: the neighbourhoods of a disc of the boundary.
-/

open Set Metric
open FloerAnalysis.GLUB (stripCurve splice)

namespace SeidelSmith

variable {X E : Type*} [TopologicalSpace X] [MetricSpace E] (e : X → E)
  (S : Set C(closedBall (0 : ℂ) 1, X)) (u v : C(closedBall (0 : ℂ) 1, X)) (ε : ℝ)

/-- The discs of `S` that are near the disc `u`, followed by `v` at a late time. -/
def laterDiscs : Set S :=
  {w | ∃ b δ : ℝ, δ < ε ∧ ε⁻¹ < b ∧ ∀ s t,
    dist (stripCurve e w.1 s t) (splice (stripCurve e u) (stripCurve e v) 0 b s t) ≤ δ}

/-- The discs of `S` that are near the disc `v`, preceded by `u` at an early time. -/
def earlierDiscs : Set S :=
  {w | ∃ b δ : ℝ, δ < ε ∧ ε⁻¹ < b ∧ ∀ s t,
    dist (stripCurve e w.1 s t) (splice (stripCurve e u) (stripCurve e v) (-b) 0 s t) ≤ δ}

/-- The discs of `S` that are near the disc `u`. -/
def nearDiscs : Set S :=
  {w | ∃ δ < ε, ∀ s t, dist (stripCurve e w.1 s t) (stripCurve e u s t) ≤ δ}

end SeidelSmith
