import Canon.FoamCategories.MarkedWeb
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Webs drawn in a disc

A web is drawn in the closed unit disc: its vertices are points of the open disc, its segments are
curves without crossings, and the free ends of its boundary segments lie on the circle. Every end
of a segment leaves its vertex in a direction, and the directions turn anticlockwise around the
vertex in the order in which the web lists the ends.

## Main definitions

* `FoamCat.MarkedWeb.IsDrawing`: the drawings of a web in the disc.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Topology

namespace FoamCat.MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col)

/-- The curve of a segment, run through from one of its ends. -/
def fromEnd (γ : B ⊕ W.Inner → ℝ → ℂ) (e : W.End) (t : ℝ) : ℂ :=
  γ e.1 (if e.2 then t else 1 - t)

/-- A drawing of a web in the closed unit disc: the segment `s` is the curve `γ s`, run through
from its start to its stop, and the end `e` of a segment leaves its vertex in the direction with
the angle `θ e`. -/
structure IsDrawing (γ : B ⊕ W.Inner → ℝ → ℂ) (θ : W.End → ℝ) : Prop where
  /-- Segments are curves. -/
  continuousOn : ∀ s, ContinuousOn (γ s) (Icc 0 1)
  /-- They run inside the circle. -/
  norm_lt : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ s t‖ < 1
  /-- They have no crossings and do not run through vertices. -/
  eq_of_eq : ∀ s s', ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ s t = γ s' t' → s' = s ∧ t' = t
  /-- The ends at a vertex, and no others, lie at one point inside the circle. -/
  vertex : ∀ v, ∀ e ∈ W.star v, ‖W.fromEnd γ e 0‖ < 1 ∧
    ∀ e', W.fromEnd γ e' 0 = W.fromEnd γ e 0 ↔ e' ∈ W.star v
  /-- The free ends lie at different points of the circle. -/
  free : ∀ e, (∀ v, e ∉ W.star v) → ‖W.fromEnd γ e 0‖ = 1 ∧
    ∀ e', W.fromEnd γ e' 0 = W.fromEnd γ e 0 → e' = e
  /-- The ends leave their vertices in certain directions. -/
  direction : ∀ v, ∀ e ∈ W.star v,
    Tendsto (fun t => (W.fromEnd γ e t - W.fromEnd γ e 0) / ‖W.fromEnd γ e t - W.fromEnd γ e 0‖)
      (𝓝[>] 0) (𝓝 (Complex.exp (θ e * Complex.I)))
  /-- The ends listed at a vertex turn around it once, anticlockwise. -/
  order : ∀ v, (W.star v).Pairwise fun e e' => θ e < θ e' ∧ θ e' < θ e + 2 * Real.pi

end FoamCat.MarkedWeb
