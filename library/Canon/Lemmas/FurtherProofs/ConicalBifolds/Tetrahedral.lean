/-
Standard bifolds at tetrahedral points.
-/
import Canon.InstantonFloer.Webs.Foam
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Isometry

/-!
# Standard bifolds at tetrahedral points

Across a facet or a seam normal coordinates leave no choice, up to isotopy.  At a tetrahedral point
they leave one, on the sphere around the point.  It is made once for all foams, with all symmetries
of the cone on the edges of a regular tetrahedron, and with a metric which is flat near the point.

## Main definitions

* `FoamBifolds.tetrahedralCone`: the cone on the edges of a regular tetrahedron.
* `FoamBifolds.TetrahedralBifold`: a standard bifold at a tetrahedral point.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb

noncomputable section

namespace FoamBifolds

/-- The vertices of a regular tetrahedron. -/
def tetrahedronVertex : Fin 4 → Space :=
  ![WithLp.toLp 2 ![1, 1, 1], WithLp.toLp 2 ![1, -1, -1], WithLp.toLp 2 ![-1, 1, -1],
    WithLp.toLp 2 ![-1, -1, 1]]

/-- The cone in `0 × ℝ³` on the edges of a regular tetrahedron. -/
def tetrahedralCone : Set SpaceTime :=
  {q | q.1 = 0 ∧ ∃ (j k : Fin 4) (s t : ℝ), 0 ≤ s ∧ 0 ≤ t ∧
    q.2 = s • tetrahedronVertex j + t • tetrahedronVertex k}

/-- A standard bifold at a tetrahedral point: space-time, singular along the cone on the edges of a
regular tetrahedron, in normal coordinates, flat near the apex, and with all symmetries of the
cone. -/
structure TetrahedralBifold where
  /-- The bifold. -/
  atlas : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime tetrahedralCone
  /-- It is in normal coordinates. -/
  isConicalAt : ∀ p ∈ tetrahedralCone, atlas.IsConicalAt p
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The metric is flat near the apex. -/
  isFlatAt : ∃ i, ∃ x ∈ atlas.domain i, atlas.chart i x = 0 ∧ ∀ᶠ y in 𝓝 x, metric.gram i y = 1
  /-- The symmetries of the cone are isometries near its apex. -/
  isIsometryAt : ∀ (ε : ℤˣ) (g : Space ≃ₗᵢ[ℝ] Space),
    g '' range tetrahedronVertex = range tetrahedronVertex →
      metric.IsIsometryAt metric (fun q => ((ε : ℤ) * q.1, g q.2)) 0

end FoamBifolds
