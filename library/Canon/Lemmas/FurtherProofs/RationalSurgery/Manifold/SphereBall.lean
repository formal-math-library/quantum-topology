/-
Two ball charts of the unit sphere that are matched by the inversion in the unit sphere.
-/
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Ball charts of the sphere

Let `v` be a point of the unit sphere of an inner product space `E` of dimension `n + 1`.  The
inverse stereographic projections from `v` and from `-v`, suitably normalised, are two smooth
open embeddings of `ℝⁿ` in the sphere,

* `Manifold.sphereBall v`, centred at `-v`, with image the complement of `v`, and
* `Manifold.sphereBall' v`, centred at `v`, with image the complement of `-v`,

and `Manifold.sphereBall_eq_sphereBall'_inversion` says that their transition map is the
inversion `x ↦ x / ‖x‖²` in the unit sphere of `ℝⁿ`.  So the sphere is the union of two copies
of `ℝⁿ` glued along the punctured spaces by the inversion.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

section LocalDiffeo

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : WithTop ℕ∞}

/-- The inverse of a chart of the maximal atlas, as a partial diffeomorphism from the model space
to the manifold. -/
def partialDiffeomorphOfChartSymm (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I k M) : PartialDiffeomorph I I H M k where
  toPartialEquiv := e.symm.toPartialEquiv
  open_source := e.open_target
  open_target := e.open_source
  contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas he
  contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas he

/-- The inverse of a chart of the maximal atlas is a local diffeomorphism at every point of the
target of the chart. -/
theorem isLocalDiffeomorphAt_chart_symm {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I k M) {y : H} (hy : y ∈ e.target) :
    IsLocalDiffeomorphAt I I k e.symm y :=
  (partialDiffeomorphOfChartSymm e he).isLocalDiffeomorphAt I I k hy

end LocalDiffeo

end FurtherProofs.RationalSurgery.Manifold
