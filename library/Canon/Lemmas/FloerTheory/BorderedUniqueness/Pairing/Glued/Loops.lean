/-
Loops along the arcs of a diagram with boundary a pointed matched circle of genus one.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# Loops at the back ends

The pairs of points of a pointed matched circle of genus one may be named either way.  A pair of
loops is told by the ends by which it leaves the puncture backwards, whatever the names.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsLoopPairAt`: loops along the arcs of the back ends, leaving
  backwards by them.

## Main results

* `FloerTheory.BorderedUniqueness.isLoopPairAt_iff`: for the torus these are the pairs of loops.
-/

open scoped Topology Real
open Set Filter BorderedFloer BorderedFloer.AnalyticDiagramTest BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The maps `γ` parametrise the two arcs as loops at the puncture: `γ s` runs along the arc of
the end `backEnd s` and leaves backwards by that end. -/
def IsLoopPairAt {Z : PointedMatchedCircle 1} (H : AnalyticBorderedDiagram Z)
    (γ : Fin 2 → Circle → H.Surface) : Prop :=
  ∀ s, Topology.IsEmbedding (γ s) ∧ range (γ s) = range (H.arc (Z.matching (backEnd s))) ∧
    γ s 1 = H.puncture ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1,
      γ s (Circle.exp (2 * π * -t)) = chartPolar H r (H.angle (backEnd s))

/-- For the torus the loops at the back ends are the pairs of loops. -/
theorem isLoopPairAt_iff {H : AnalyticBorderedDiagram torusCircle}
    {γ : Fin 2 → Circle → H.Surface} : IsLoopPairAt H γ ↔ IsLoopPair H γ := by
  simp only [IsLoopPairAt, IsLoopPair, matching_backEnd]

end FloerTheory.BorderedUniqueness

end
