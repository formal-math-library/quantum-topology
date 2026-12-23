/-
A short pair of crossings near a tangency.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin

/-!
# Short pairs

Near a tangency of two families of branches a pair of marked crossings is short: both components
run between the two crossings over the small disc round the tangency, at the time of the tangency
and at the time looked at, and meet the waiting one first in the direction of their runs.

## Main definitions

* `KhovanovStudies.LasagnaBraid.IsShortArc`, `IsShortPair`: the arcs and the pair.

This file contains helper definitions only.
-/

noncomputable section

open FoamCat Knot Set Metric
open Diagram (vertProj)
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

variable {n : ℕ} (Q : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e v : ℝ)
  (c : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (forth : Bool)

/-- The component `i` comes to `μ 1` before `μ 0`, forwards if `forth`, and stays over the disc
between them at both times. -/
structure IsShortArc (i : Fin n) (μ : Fin 2 → ℝ) : Prop where
  /-- The waiting crossing comes first. -/
  order : bif forth then μ 1 < μ 0 else μ 0 < μ 1
  /-- The arc is over the disc at the first time. -/
  near : ∀ w ∈ uIcc (μ 1) (μ 0), vertProj (Q e i w) ∈ closedBall c ρ
  /-- It is over the disc at the second time. -/
  near' : ∀ w ∈ uIcc (μ 1) (μ 0), vertProj (Q v i w) ∈ closedBall c ρ

/-- **A short pair**: the marks `M` lie over crossings of short arcs of `hi` and `lo` at the time
`v`, the first of which is over at the waiting one. -/
structure IsShortPair (M : Fin 2 → Fin n × ℝ) (hi lo : Fin n) : Prop where
  /-- The components differ. -/
  ne : hi ≠ lo
  /-- The marks are over the disc at the first time. -/
  near : ∀ a, vertProj (Q e (M a).1 (M a).2) ∈ closedBall c ρ
  /-- The crossings are those of two short arcs. -/
  exists_arcs : ∃ μ ν : Fin 2 → ℝ,
    (∀ a, planeProj (Q v hi (μ a)) = planeProj (Q v (M a).1 (M a).2) ∧
      planeProj (Q v lo (ν a)) = planeProj (Q v (M a).1 (M a).2)) ∧
    Q v lo (ν 1) 2 < Q v hi (μ 1) 2 ∧
    IsShortArc Q e v c ρ forth hi μ ∧ IsShortArc Q e v c ρ forth lo ν

end KhovanovStudies.LasagnaBraid

end
