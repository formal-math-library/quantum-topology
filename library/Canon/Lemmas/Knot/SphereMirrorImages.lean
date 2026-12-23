/-
Mirror images of links of the 3-sphere in any reflection.
-/
import Canon.Knot.SphereMirror
import Canon.Lemmas.Checks.Knot.SphereRotation

/-!
# Mirror images in the 3-sphere

Every linear isometry of determinant `-1` carries a link of the 3-sphere to a link isotopic to its
mirror image: the choice of the reflection does not matter.

## Main result

* `Knot.Link.isotopicB_rotate_sphereMirror`
-/

open scoped Manifold ContDiff
open Metric Module

noncomputable section

namespace Knot

/-- The reflection of the 3-sphere has determinant `-1`. -/
private theorem det_sphereMirrorMap : LinearMap.det (sphereMirrorMap.toLinearEquiv :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (sphereMirrorMap.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![1, 1, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, sphereMirrorMap_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **The choice of the reflection does not matter.**  The image of a link of the 3-sphere under a
linear isometry of determinant `-1` is isotopic to its mirror image. -/
theorem Link.isotopicB_rotate_sphereMirror {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hA : LinearMap.det (A.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1) :
    (L.rotate A).IsotopicB L.sphereMirror := by
  have h := Checks.SphereRotation.isotopic_rotate_of_det_eq_one L.sphereMirror
    (A * sphereMirrorMap) (by
      have h := LinearMap.det_comp (A.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _)
        sphereMirrorMap.toLinearEquiv
      rwa [hA, det_sphereMirrorMap, neg_one_mul, neg_neg] at h)
  have e : L.sphereMirror.rotate (A * sphereMirrorMap) = L.rotate A := by
    refine Link.ext fun i t => Subtype.ext ?_
    show A (sphereMirrorMap (sphereMirrorMap (L i t))) = A (L i t)
    refine congrArg A ?_
    ext j
    rw [sphereMirrorMap_apply, sphereMirrorMap_apply]
    fin_cases j <;> simp
  rwa [e] at h

end Knot
