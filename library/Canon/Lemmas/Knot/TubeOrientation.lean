/-
The determinant criterion for a map of `ℝ × ℂ` into the 3-sphere to preserve orientation.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.Manifold.SphereTangent

/-!
# Orientation of maps of `ℝ × ℂ` into the 3-sphere, by a determinant

The space `ℝ × ℂ` is oriented by the ordered basis `(1, 0)`, `(0, 1)`, `(0, i)`, and the unit
sphere of `ℝ⁴` is oriented as the boundary of the unit ball, outward normal first.  A map
`f : ℝ × ℂ → S³` differentiable at `x` then preserves orientation at `x` exactly when the four
vectors of `ℝ⁴` formed by the point `f x` and the derivatives of `f` at `x` in the directions
`(1, 0)`, `(0, 1)` and `(0, i)` have positive determinant.

## Main results

* `Manifold.preservesAt_stdOrientationRealComplex_sphereOrientation_iff`: the criterion.
-/

open scoped Manifold
open Module Metric

noncomputable section

namespace Manifold

/-- The determinant of four vectors of `ℝ⁴` in the standard basis is the determinant of the
matrix whose rows are the vectors. -/
theorem basisFun_det_eq_det_of (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det v = (Matrix.of fun a b => v a b).det := by
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1

/-- The derivative in `ℝ⁴` of a map of `ℝ × ℂ` into the 3-sphere is the differential of the map
followed by the differential of the inclusion of the sphere. -/
theorem fderiv_coe_sphere_comp {f : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {x : ℝ × ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x) (v : ℝ × ℂ) :
    fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x v =
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) (f x) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x v) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f x) :=
    ((contMDiff_coe_sphere (m := 1)) (f x)).mdifferentiableAt one_ne_zero
  have h := mfderiv_comp x hι hf
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘ f) x =
      fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x := mfderiv_eq_fderiv
  rw [← h2, h]
  rfl

/-- A linear equivalence from `ℝ × ℂ` to a tangent space of the 3-sphere carries the standard
orientation of `ℝ × ℂ` to the standard orientation of the sphere exactly when the position vector
followed by the images in `ℝ⁴` of `(1, 0)`, `(0, 1)`, `(0, i)` has positive determinant. -/
theorem map_stdOrientationRealComplex_eq_sphereOrientation_iff
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (A : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡 3) y)
    (hA : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    {w₁ w₂ w₃ : EuclideanSpace ℝ (Fin 4)}
    (h₁ : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) y (A (1, 0)) = w₁)
    (h₂ : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) y (A (0, 1)) = w₂)
    (h₃ : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) y (A (0, Complex.I)) = w₃) :
    _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) y) (finCongr hA)
        (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A Manifold3.stdOrientationRealComplex) =
      (sphereOrientation 3).toFun y ↔
    0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
        (![(y : EuclideanSpace ℝ (Fin 4)), w₁, w₂, w₃] a) b).det := by
  rw [Manifold3.stdOrientationRealComplex_eq, ← Basis.orientation_map, ← Basis.orientation_reindex,
    basis_orientation_eq_sphereOrientation_iff, basisFun_det_eq_det_of]
  have hfam : (Fin.cons (y : EuclideanSpace ℝ (Fin 4)) fun j : Fin 3 =>
      mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) y
        ((((Manifold3.realComplexBasis.reindex
          (finCongr Manifold3.finrank_real_prod_complex.symm)).map A).reindex (finCongr hA))
            (finCongr finrank_euclideanSpace_fin.symm j)) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![(y : EuclideanSpace ℝ (Fin 4)), w₁, w₂, w₃] := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · rfl
    · have hj : (((Manifold3.realComplexBasis.reindex
          (finCongr Manifold3.finrank_real_prod_complex.symm)).map A).reindex (finCongr hA))
            (finCongr finrank_euclideanSpace_fin.symm j) = A (Manifold3.realComplexBasis j) := by
        simp [Basis.reindex_apply, Basis.map_apply]
      simp only [Fin.cons_succ]
      rw [hj]
      fin_cases j
      · simpa [Manifold3.realComplexBasis_zero] using h₁
      · simpa [Manifold3.realComplexBasis_one] using h₂
      · simpa [Manifold3.realComplexBasis_two] using h₃
  rw [hfam]

/-- If the determinant of a vector followed by the images of `(1, 0)`, `(0, 1)`, `(0, i)` under
a linear map of `ℝ × ℂ` into `ℝ⁴` does not vanish, the linear map is injective. -/
theorem injective_of_det_ne_zero (y : EuclideanSpace ℝ (Fin 4))
    (G : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
    (h : (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
        (![y, G (1, 0), G (0, 1), G (0, Complex.I)] a) b).det ≠ 0) :
    Function.Injective G := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  by_contra hne
  apply h
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  have hv' : v = v.1 • ((1, 0) : ℝ × ℂ) + v.2.re • ((0, 1) : ℝ × ℂ) +
      v.2.im • ((0, Complex.I) : ℝ × ℂ) := by
    refine Prod.ext ?_ ?_
    · simp
    · apply Complex.ext <;> simp
  have hG : v.1 • G (1, 0) + v.2.re • G (0, 1) + v.2.im • G (0, Complex.I) = 0 := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← hv', hv]
  refine ⟨![0, v.1, v.2.re, v.2.im], ?_, ?_⟩
  · intro h0
    apply hne
    have h1 : v.1 = 0 := by simpa using congrFun h0 1
    have h2 : v.2.re = 0 := by simpa using congrFun h0 2
    have h3 : v.2.im = 0 := by simpa using congrFun h0 3
    exact Prod.ext h1 (Complex.ext h2 h3)
  · funext j
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w j) hG
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply, Pi.zero_apply]
    simpa using this

/-- A map of `ℝ × ℂ` into the 3-sphere preserves orientation at a point, for the standard
orientation of `ℝ × ℂ` and the standard orientation of the sphere, exactly when the position
vector of the image point followed by the derivatives of the map, read in `ℝ⁴`, in the directions
`(1, 0)`, `(0, 1)` and `(0, i)` has positive determinant. -/
theorem preservesAt_stdOrientationRealComplex_sphereOrientation_iff
    {f : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {x : ℝ × ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
        (sphereOrientation 3) f x ↔
      0 < (Matrix.of fun (a : Fin 4) (b : Fin 4) =>
        (![(f x : EuclideanSpace ℝ (Fin 4)),
          fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x (1, 0),
          fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x (0, 1),
          fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x (0, Complex.I)] a) b).det := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (f x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  constructor
  · rintro ⟨A, hA, hor⟩
    exact (map_stdOrientationRealComplex_eq_sphereOrientation_iff (f x) A A.finrank_eq
      (by rw [fderiv_coe_sphere_comp hf]; exact congrArg _ (hA _))
      (by rw [fderiv_coe_sphere_comp hf]; exact congrArg _ (hA _))
      (by rw [fderiv_coe_sphere_comp hf]; exact congrArg _ (hA _))).1 hor
  · intro hdet
    have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x).toLinearMap := by
      have h1 := injective_of_det_ne_zero (f x : EuclideanSpace ℝ (Fin 4))
        (fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x).toLinearMap hdet.ne'
      intro (v : ℝ × ℂ) (w : ℝ × ℂ) hvw
      apply h1
      show fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x v =
        fderiv ℝ (fun y => (f y : EuclideanSpace ℝ (Fin 4))) x w
      rw [fderiv_coe_sphere_comp hf v, fderiv_coe_sphere_comp hf w]
      exact congrArg _ hvw
    have hdim : finrank ℝ (ℝ × ℂ) = finrank ℝ (TangentSpace (𝓡 3) (f x)) := by
      rw [Manifold3.finrank_real_prod_complex]
      exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
    let A : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace (𝓡 3) (f x) :=
      LinearEquiv.ofInjectiveOfFinrankEq
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x).toLinearMap hinj hdim
    have hA : ∀ v, A v = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f x v := fun v =>
      LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq _ hinj hdim) v
    refine ⟨A, hA, ?_⟩
    exact (map_stdOrientationRealComplex_eq_sphereOrientation_iff (f x) A A.finrank_eq
      (by rw [fderiv_coe_sphere_comp hf]; exact congrArg _ (hA _))
      (by rw [fderiv_coe_sphere_comp hf]; exact congrArg _ (hA _))
      (by rw [fderiv_coe_sphere_comp hf]; exact congrArg _ (hA _))).2 hdet

end Manifold
