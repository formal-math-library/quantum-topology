/-
The reflection of the 3-sphere that gives mirror images of links.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TrefoilMirror
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The reflection of the 3-sphere

The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` is a diffeomorphism of the 3-sphere that
reverses its orientation, and it carries a link of `ℝ³`, seen in the sphere, to its mirror image.

## Main results

* `Braid.reflectDiffeomorph_reverses`: the reflection reverses the orientation of the sphere.
* `Braid.mirror_toSphere_eq_mapDiffeo`: the mirror image is the image under the reflection.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Braid

variable {m : ℕ}

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` of the 3-sphere, as a
diffeomorphism. -/
def reflectDiffeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv Knot.reflectFour
  contMDiff_toFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) Knot.reflectFour).of_le le_top
  contMDiff_invFun :=
    haveI := Manifold.fact_finrank_euclideanSpace_succ 3
    (Manifold.contMDiff_sphereEquiv (n := 3) Knot.reflectFour.symm).of_le le_top

/-- The reflection of `ℝ⁴` in the hyperplane `x₂ = 0` has negative determinant. -/
theorem det_reflectFour_neg :
    LinearMap.det (Knot.reflectFour.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (Knot.reflectFour.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![1, 1, -1, 1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [Knot.reflectFour_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)` reverses the orientation of the
3-sphere. -/
theorem reflectDiffeomorph_reverses :
    (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3)
      reflectDiffeomorph :=
  (Manifold.reverses_sphereEquiv_iff 3 Knot.reflectFour).2 det_reflectFour_neg

/-- The mirror image of a link of `ℝ³`, seen in the 3-sphere, is the image of the link under the
reflection of the sphere. -/
theorem mirror_toSphere_eq_mapDiffeo (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    K.mirror.toSphere = K.toSphere.mapDiffeo reflectDiffeomorph :=
  Knot.Link.ext fun i t => (Knot.sphereReflect_stereoInv (K i t)).symm

end Braid
