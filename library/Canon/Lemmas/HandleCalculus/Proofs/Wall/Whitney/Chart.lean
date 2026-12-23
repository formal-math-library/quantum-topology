/-
Plane coordinates of a sphere tube.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Position.Transverse
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.PlaneChart
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Analysis.Complex.Basic

/-!
# Plane coordinates of a sphere tube

The sphere less the antipode of a point is the complex plane by stereographic projection, so a
sphere tube less a fibre is `ℂ × ℂ`.

## Main definitions

* `HandleCalculus.Wall.chartTube`, `HandleCalculus.Wall.tubeCoords`: the tube as `ℂ × ℂ`.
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

variable {M : ClosedFour} {F : SphereModel → M.carrier}

/-- The tube less a fibre as `ℂ × ℂ`. -/
def chartTube (F : SphereModel → M.carrier) (o : S2) (z : ℂ × ℂ) : M.carrier :=
  F (planeChart o z.1, toR2 z.2)

/-- The coordinates in the tube less a fibre. -/
def tubeCoords (F : SphereModel → M.carrier) (o : S2) (y : M.carrier) : ℂ × ℂ :=
  (planeCoord o (sphereCoords F y).1, toR2.symm (sphereCoords F y).2)

/-- The coordinates of a point given by coordinates. -/
theorem IsSphereTube.tubeCoords_chartTube (hF : IsSphereTube M F) (o : S2) (z : ℂ × ℂ) :
    tubeCoords F o (chartTube F o z) = z := by
  rw [tubeCoords, chartTube, hF.sphereCoords_apply, planeCoord_planeChart,
    LinearIsometryEquiv.symm_apply_apply]

/-- The coordinates are injective. -/
theorem IsSphereTube.injective_chartTube (hF : IsSphereTube M F) (o : S2) :
    Injective (chartTube F o) :=
  LeftInverse.injective (hF.tubeCoords_chartTube o)

/-- The coordinates cover the tube less the fibre. -/
theorem range_chartTube (F : SphereModel → M.carrier) (o : S2) :
    range (chartTube F o) = F '' ({-o}ᶜ ×ˢ univ) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(planeChart o z.1, toR2 z.2), ⟨planeChart_ne o z.1, trivial⟩, rfl⟩
  · rintro ⟨q, ⟨hq, -⟩, rfl⟩
    exact ⟨(planeCoord o q.1, toR2.symm q.2), by
      rw [chartTube, planeChart_planeCoord hq, LinearIsometryEquiv.apply_symm_apply]⟩

/-- The point with given coordinates in the tube less the fibre. -/
theorem IsSphereTube.chartTube_tubeCoords (hF : IsSphereTube M F) {o : S2} {y : M.carrier}
    (hy : y ∈ range (chartTube F o)) : chartTube F o (tubeCoords F o y) = y := by
  obtain ⟨z, rfl⟩ := hy
  rw [hF.tubeCoords_chartTube]

/-- The coordinates are a local diffeomorphism. -/
theorem IsSphereTube.isLocalDiffeomorph_chartTube (hF : IsSphereTube M F) (o : S2) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (chartTube F o) := fun z => by
  have h := ((isLocalDiffeomorph_planeChart o) z.1).prodMap
    (toR2.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z.2)
  have h' := IsLocalDiffeomorphAt.comp _ _ h (hF.isLocalDiffeomorph _)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
  exact h'

/-- The range of the coordinates is open. -/
theorem IsSphereTube.isOpen_range_chartTube (hF : IsSphereTube M F) (o : S2) :
    IsOpen (range (chartTube F o)) :=
  (hF.isLocalDiffeomorph_chartTube o).isOpen_range

/-- The coordinates are smooth on their range. -/
theorem IsSphereTube.contMDiffAt_tubeCoords (hF : IsSphereTube M F) {o : S2} {y : M.carrier}
    (hy : y ∈ range (chartTube F o)) : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ (tubeCoords F o) y := by
  rw [range_chartTube] at hy
  obtain ⟨q, ⟨hq, -⟩, rfl⟩ := hy
  have hs := hF.contMDiffAt_sphereCoords (mem_range_self q)
  refine ContMDiffAt.prodMk_space ?_ ?_
  · exact (contMDiffAt_planeCoord (by rw [hF.sphereCoords_apply]; exact hq)).comp _
      (contMDiffAt_fst.comp _ hs)
  · exact toR2.symm.toContinuousLinearEquiv.toDiffeomorph.contMDiff.contMDiffAt.comp _
      (contMDiffAt_snd.comp _ hs)

/-- A point of the tube less the fibre is on the core exactly when its second coordinate
vanishes. -/
theorem IsSphereTube.chartTube_mem_core_iff (hF : IsSphereTube M F) (o : S2) {z : ℂ × ℂ} :
    chartTube F o z ∈ sphereCore F ↔ z.2 = 0 := by
  rw [chartTube, hF.mem_core_iff]
  exact toR2.map_eq_zero_iff

end HandleCalculus.Wall
