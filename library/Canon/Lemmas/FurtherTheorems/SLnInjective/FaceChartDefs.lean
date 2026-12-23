/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.Stated
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Half-plane charts of the faces of an ideal triangulation

The open face of an ideal triangle is an open half-plane, and each of its sides is an interval of
the boundary line.  For webs over a triangulated surface it is enough that these coordinates fit
together across the edges near one point of every edge, its *port*.

## Main definitions

* `FurtherTheorems.SLnInjective.portPlace k`: the place of the port of the side `k` on the line.
* `FurtherTheorems.SLnInjective.IsFaceCharts o lam κ`: the maps `κ f` are coordinates of this kind.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The place of the port of the side `k` on the line `x₀ = 0`: the ports of the sides `0`, `1`
and `2` are at `2`, `0` and `-2`, as the boundary of the half-plane `x₀ ≥ 0` runs in the direction
of decreasing `x₁`. -/
def portPlace (k : Fin 3) : ℝ :=
  2 - 2 * (k : ℝ)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- The maps `κ f` are *half-plane charts of the faces* of the ideal triangulation `lam`: `κ f`
is an oriented chart of the open face `f` on the half-plane `x₀ > 0`.  In the window of half-width
`1/2` around the port of a side the line `x₀ = 0` is sent to that side, against its direction; the
charts of the two sides of an interior edge differ there by a half-turn and are a chart across the
edge, and the chart at a boundary edge is one of the surface with boundary. -/
structure IsFaceCharts (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E) (κ : F → EuclideanSpace ℝ (Fin 2) → S) : Prop where
  /-- The charts are smooth over the open face. -/
  contMDiffAt : ∀ f p, 0 < p 0 → ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) p
  /-- The charts preserve orientation over the open face. -/
  preservesAt : ∀ f p, 0 < p 0 → (Manifold.Orientation.euclidean 2).PreservesAt o (κ f) p
  /-- The charts are injective over the open face. -/
  injOn : ∀ f, InjOn (κ f) {p | 0 < p 0}
  /-- The half-plane is the open face. -/
  image_eq : ∀ f, κ f '' {p | 0 < p 0} =
    {s | ∃ x : Surface.idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ lam.faceMap f x = s}
  /-- The points at a distance from the line form a closed set of the surface. -/
  isClosed_image : ∀ f δ, 0 < δ → IsClosed (κ f '' {p | δ ≤ p 0})
  /-- The line is sent to the side, against its direction. -/
  exists_side : ∀ f k, ∃ τ : ℝ → ℝ, StrictAntiOn τ (Ioo (-(1 / 2)) (1 / 2)) ∧
    ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), lam.IsSidePoint f k (τ s) (κ f !₂[0, portPlace k + s])
  /-- The charts of two glued sides differ by a half-turn. -/
  glued : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
    ∀ t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      κ f !₂[t, portPlace k + s] = κ g !₂[-t, portPlace l - s]
  /-- At the port of an interior edge there is a chart across the edge. -/
  interior_port : ∀ f k, ¬ lam.IsBoundaryEdge (lam.side f k) →
    ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) !₂[0, portPlace k + s] ∧
        (Manifold.Orientation.euclidean 2).PreservesAt o (κ f) !₂[0, portPlace k + s]
  /-- At the port of a boundary edge there is a chart of the surface with boundary. -/
  boundary_port : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ∀ x : EuclideanHalfSpace 2,
    x.1 0 = 0 → x.1 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y : EuclideanHalfSpace 2 => κ f y.1) x ∧
        Skein.halfPlaneOrientation.PreservesAt o (fun y : EuclideanHalfSpace 2 => κ f y.1) x

end FurtherTheorems.SLnInjective
