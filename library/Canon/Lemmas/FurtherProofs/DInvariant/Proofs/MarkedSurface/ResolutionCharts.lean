import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Resolving a crossing

In a chart `e` of a space `S` with values in the plane, let a subset `K` be the cross (the union
of the two axes) and let a second subset `K₁` be a smoothing of the cross: the two axes outside
the open square `|re z| + |im z| < 1` together with two opposite sides of that square; outside
the chart the two subsets agree.  This file shows, in terms of charts alone:

# Immersed loops and arcs

The second half of the file produces charts from parametrisations.

# Two crossing diameters of the disc

The closed unit disc with marked points on the unit circle, among them `1`, `i`, `-1`, `-i`.

# Closed curves between two graphs

For a function `m ≥ 0` on the line, the region between the graphs of `-m` and `m` over an
interval `[a, b]` and the closed curve that bounds it are the images of a rectangle and of its
boundary under the rescaling `(x, y) ↦ (x, m x * y)` of the vertical lines.
-/

open Topology Complex

namespace FurtherProofs.DInvariant.MarkedSurface

open _root_.MarkedSurface

/-! ### Smoothings in sheared coordinates -/

/-! ### Replacing a crossing by a smoothing -/

/-! ### Resolutions of curve diagrams -/

/-! ### Immersed loops and arcs -/

/-! ### The figure-eight curve -/

/-! ### The nodal cubic -/

/-! ### The two diameters of the closed unit disc on the axes -/

section crossedDiameters

open Metric

/-- A planar chart for `K` at `p` is one for every set that agrees with `K` on an open
neighbourhood of `p`. -/
theorem PlanarAt.of_inter_eq {S : Type*} [TopologicalSpace S] {K K' U : Set S} {p : S}
    {A : Set ℂ} (hK : PlanarAt K p A) (hU : IsOpen U) (hp : p ∈ U) (h : K ∩ U = K' ∩ U) :
    PlanarAt K' p A := by
  obtain ⟨e, hpe, hp0, hKe⟩ := hK
  rw [image_inter_source_eq_iff] at hKe
  refine ⟨e.restrOpen U hU, ⟨hpe, hp⟩, hp0, ?_⟩
  rw [image_inter_source_eq_iff]
  rintro x ⟨hx, hxU⟩
  have h1 : x ∈ K' ↔ x ∈ K := by
    have h2 : x ∈ K ∩ U ↔ x ∈ K' ∩ U := by rw [h]
    exact ⟨fun hx' => (h2.2 ⟨hx', hxU⟩).1, fun hx' => (h2.1 ⟨hx', hxU⟩).1⟩
  exact h1.trans (hKe x hx)

end crossedDiameters

end FurtherProofs.DInvariant.MarkedSurface
