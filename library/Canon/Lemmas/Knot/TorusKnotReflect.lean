/-
The torus knots `T(p, q)` and `T(p, -q)` and the conjugation of the first coordinate.
-/
import Canon.Knot.Torus
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The reflection of `T(p, q)`

Changing the sign of the second coordinate of `ℝ⁴ = ℂ²` conjugates `z₁`, and so carries the
parametrised knot `T(p, q)` point by point onto `T(p, -q)`.

## Main results

* `Knot.exists_reversing_diffeomorph_neg_one`: the reflection of the sphere.
* `Knot.exists_reflection_torusKnot`: the reflection of the torus knots, on the sphere and on space.
* `Knot.exists_reversing_diffeomorph_torusKnot_neg`: it reverses the orientation.
* `Knot.exists_diffeomorph_torusKnot_neg`
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The sign change of the second coordinate of `ℝ⁴` is a diffeomorphism of the sphere that reverses
the orientation. -/
theorem exists_reversing_diffeomorph_neg_one :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) D ∧
        ∀ x, (D x : EuclideanSpace ℝ (Fin 4)) = !₂[x.1 0, -x.1 1, x.1 2, x.1 3] := by
  let C : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
      if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hdet : LinearMap.det (C.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
    have hC : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (C.toLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        Matrix.diagonal ![1, -1, 1, 1] := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [C]
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, hC,
      Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
  refine ⟨{ toEquiv := Manifold.sphereEquiv C
            contMDiff_toFun := (Manifold.contMDiff_sphereEquiv C).of_le le_top
            contMDiff_invFun := (Manifold.contMDiff_sphereEquiv C.symm).of_le le_top },
    (Manifold.reverses_sphereEquiv_iff 3 C).2 hdet, fun x => ?_⟩
  show C x = _
  ext j
  fin_cases j <;> simp [C]

/-- The reflection of `ℝ³` in the plane `y = 0` extends to a diffeomorphism of the sphere that
reverses the orientation and carries `T(p, q)` point by point onto `T(p, -q)`. -/
theorem exists_reflection_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (h' : Int.gcd p (-q) = 1) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) D ∧
        (∀ x, D (stereoInv x) = stereoInv !₂[x 0, -x 1, x 2]) ∧
        ∀ i t, torusKnot p (-q) h' i t = D (torusKnot p q h i t) := by
  obtain ⟨D, hD, hDx⟩ := exists_reversing_diffeomorph_neg_one
  refine ⟨D, hD, fun x => Subtype.ext ?_, fun i t => Subtype.ext ?_⟩
  · have hn : ‖(!₂[x 0, -x 1, x 2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    rw [hDx, stereoInv_apply, stereoInv_apply, hn]
    ext j
    fin_cases j <;> simp [neg_div]
  · rw [hDx]
    show torusCurve p (-q) 0 t = !₂[torusCurve p q 0 t 0, -torusCurve p q 0 t 1,
      torusCurve p q 0 t 2, torusCurve p q 0 t 3]
    ext j
    fin_cases j <;>
      simp [torusCurve, torusPoint, h, Int.gcd_neg]

/-- An orientation-reversing diffeomorphism of the sphere carries `T(p, q)` point by point onto
`T(p, -q)`. -/
theorem exists_reversing_diffeomorph_torusKnot_neg (p q : ℤ) (h : Int.gcd p q = 1)
    (h' : Int.gcd p (-q) = 1) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) D ∧
        ∀ i t, torusKnot p (-q) h' i t = D (torusKnot p q h i t) :=
  (exists_reflection_torusKnot p q h h').imp fun _ hD => ⟨hD.1, hD.2.2⟩

/-- A diffeomorphism of the sphere carries `T(p, q)` point by point onto `T(p, -q)`. -/
theorem exists_diffeomorph_torusKnot_neg (p q : ℤ) (h : Int.gcd p q = 1)
    (h' : Int.gcd p (-q) = 1) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ∀ i t, torusKnot p (-q) h' i t = D (torusKnot p q h i t) :=
  (exists_reversing_diffeomorph_torusKnot_neg p q h h').imp fun _ hD => hD.2

end Knot
