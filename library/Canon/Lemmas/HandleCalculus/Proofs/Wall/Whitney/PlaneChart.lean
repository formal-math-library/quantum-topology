/-
The sphere less a point as the complex plane.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The plane chart of the sphere

By stereographic projection the two-sphere less the antipode of a point is the complex plane.

## Main definitions

* `HandleCalculus.Wall.planeChart`, `HandleCalculus.Wall.planeCoord`
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The isometry of the complex numbers and the plane. -/
private abbrev toR2 : ℂ ≃ₗᵢ[ℝ] R2 := Complex.orthonormalBasisOneI.repr

/-- The plane as the sphere less the antipode of `o`. -/
def planeChart (o : S2) (z : ℂ) : S2 := (chartAt R2 o).symm (toR2 z)

/-- The point of the plane over a point of the sphere. -/
def planeCoord (o : S2) (x : S2) : ℂ := toR2.symm (chartAt R2 o x)

/-- The chart is defined off the antipode. -/
private theorem source_chart (o : S2) : (chartAt R2 o).source = {-o}ᶜ :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  stereographic'_source _

/-- The chart is onto the plane. -/
private theorem target_chart (o : S2) : (chartAt R2 o).target = univ :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  stereographic'_target _

/-- The coordinate of a chart point. -/
theorem planeCoord_planeChart (o : S2) (z : ℂ) : planeCoord o (planeChart o z) = z := by
  rw [planeCoord, planeChart, (chartAt R2 o).right_inv (by rw [target_chart]; trivial),
    LinearIsometryEquiv.symm_apply_apply]

/-- The point with the coordinate of a point. -/
theorem planeChart_planeCoord {o x : S2} (hx : x ≠ -o) : planeChart o (planeCoord o x) = x := by
  rw [planeCoord, planeChart, LinearIsometryEquiv.apply_symm_apply,
    (chartAt R2 o).left_inv (by rw [source_chart]; exact hx)]

/-- The chart misses the antipode. -/
theorem planeChart_ne (o : S2) (z : ℂ) : planeChart o z ≠ -o := by
  have h := (chartAt R2 o).map_target (x := toR2 z) (by rw [target_chart]; trivial)
  rwa [source_chart] at h

/-- The chart is injective. -/
theorem injective_planeChart (o : S2) : Injective (planeChart o) :=
  LeftInverse.injective (planeCoord_planeChart o)

/-- The chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_planeChart (o : S2) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (planeChart o) := fun z =>
  IsLocalDiffeomorphAt.comp _ _ (toR2.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z)
    (Manifold.isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas o)
      (by rw [target_chart]; trivial))

/-- The coordinate is smooth off the antipode. -/
theorem contMDiffAt_planeCoord {o x : S2} (hx : x ≠ -o) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (planeCoord o) x :=
  toR2.symm.toContinuousLinearEquiv.toDiffeomorph.contMDiff.contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas o)
      (by rw [source_chart]; exact hx))

end HandleCalculus.Wall
