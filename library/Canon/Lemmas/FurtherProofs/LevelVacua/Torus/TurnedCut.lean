/-
Cuts of the torus with marked points along images of a circle.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.Surfaces

/-!
# Cuts of the marked torus along images of a circle

A linear map of the torus `ℝ² / ℤ²` carries the circle `x₀ = 0` to another circle, along which the
torus with marked points is cut into a marked sphere.

## Main definitions

* `LevelVacua.turnedCut`: the cut.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus FarTopology.ConformalBlocks
open Manifold Manifold.FlatTorus
open scoped Manifold ContDiff

namespace LevelVacua

/-- The first direction of the plane, carried by a linear map of the torus. -/
def turnedRay (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (y : FlatTorus 2) :
    Module.RaySpace (EuclideanSpace ℝ (Fin 2)) :=
  Module.Ray.map (((matrixDiffeo A).mfderivToContinuousLinearEquiv (by simp)
    ((matrixDiffeo A).symm y)).toLinearEquiv) (planeRay 0)

/-- Its value at an image point. -/
theorem turnedRay_matrixDiffeo (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (y : FlatTorus 2) :
    turnedRay A (matrixDiffeo A y) = Module.Ray.map (((matrixDiffeo A
      ).mfderivToContinuousLinearEquiv (by simp) y).toLinearEquiv) (planeRay 0) := by
  rw [turnedRay, (matrixDiffeo A).symm_apply_apply]

/-- **The cut of the marked torus** along the image of the circle `x₀ = 0` under the linear map with
the matrix `A`. -/
def turnedCut (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (M : Finset ℝ)
    (hM : ∀ t ∈ M, matrixDiffeo A⁻¹ (proj !₂[t, 1 / 2]) ∉ Set.range seam) :
    SurfaceCut (circleTorus M) := by
  classical
  let Y : Finset (FlatTorus 2) := M.image fun t => matrixDiffeo A⁻¹ (proj !₂[t, 1 / 2])
  let r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2)) := fun x =>
    let y := Function.invFunOn collapse (Set.range seam)ᶜ x
    Module.Ray.map (collapseFrame y) (turnedRay A⁻¹ y)
  have hY : ∀ y ∈ Y, y ∉ Set.range seam := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hy
    exact hM t ht
  exact {
    source := markedPoleSphere 0 (Y.image collapse) r
    target := markedTorusWith Y (turnedRay A⁻¹)
    fst := northPoint 0 _ r
    snd := southPoint 0 _ r
    glueingMap := poleGlueingMap
    glueing := torusGlueing 0 _ r Y _ rfl
      (fun y => ⟨fun hy => ⟨hY y hy, Finset.mem_image_of_mem _ hy⟩, fun ⟨hy, h⟩ => by
        obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 h
        exact bijOn_collapse_compl_range_seam.injOn (hY z hz) hy hzy ▸ hz⟩)
      fun y hy => by
        simp only [r, bijOn_collapse_compl_range_seam.injOn.leftInvOn_invFunOn (hY y hy)]
    diffeo := ⟨matrixDiffeo A⁻¹, preserves_matrixDiffeo A⁻¹, by
      show matrixDiffeo A⁻¹ '' (M.image fun t => proj !₂[t, 1 / 2] : Finset (FlatTorus 2)) = _
      rw [Finset.coe_image, Set.image_image]
      exact Finset.coe_image.symm, fun p _ => turnedRay_matrixDiffeo A⁻¹ p.1⟩ }

end LevelVacua

end
