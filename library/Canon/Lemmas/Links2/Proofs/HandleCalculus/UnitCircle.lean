import Canon.Lemmas.Bordism.StableInvariance.SurgeryModel
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The unit circle of the plane and that of the complex numbers

The unit sphere of the Euclidean plane and the group `Circle` of complex numbers of modulus one are
diffeomorphic by the usual coordinates, and the orientation of the sphere as the boundary of the
unit disc goes to the counterclockwise orientation.

## Main definitions

* `Published2.Links.HandleCalculus.circleEquiv`: the diffeomorphism.

## Main results

* `Published2.Links.HandleCalculus.preserves_circleEquiv`: it preserves the orientation.
-/

open Set Metric Module
open Manifold.CircleSurgery (circleVector norm_circleVector contMDiff_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HandleCalculus

/-- The unit circle of the plane is that of the complex numbers. -/
def circleEquiv : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle :=
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hne : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Complex.orthonormalBasisOneI.repr.symm u ≠ 0 := fun u h => by
    rw [LinearIsometryEquiv.map_eq_zero_iff] at h
    exact ne_zero_of_mem_unit_sphere u h
  { toFun := fun u => PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm u)
    invFun := fun θ => ⟨circleVector θ, mem_sphere_zero_iff_norm.2 (norm_circleVector θ)⟩
    left_inv := fun u => Subtype.ext (by
      show Complex.orthonormalBasisOneI.repr _ = _
      rw [PlanarDomain.coe_dir (hne u), LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere,
        Complex.ofReal_one, div_one, LinearIsometryEquiv.apply_symm_apply])
    right_inv := fun θ => by
      have h := PlanarDomain.dir_mul_coe one_pos θ
      rw [Complex.ofReal_one, one_mul] at h
      show PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm
        (Complex.orthonormalBasisOneI.repr (θ : ℂ))) = θ
      rw [LinearIsometryEquiv.symm_apply_apply, h]
    contMDiff_toFun := fun u => (PlanarDomain.contMDiffAt_dir (hne u)).comp u
      (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        Complex.orthonormalBasisOneI.repr.symm u)
      ((Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp contMDiff_coe_sphere) u)
    contMDiff_invFun := contMDiff_circleVector.codRestrict_sphere _ }

/-- The plane coordinates of a point of the circle. -/
theorem circleVector_circleEquiv (u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleVector (circleEquiv u) = u :=
  congrArg Subtype.val (circleEquiv.left_inv u)

/-- The coordinate of the line keeps the orientation. -/
theorem preserves_apply_zero : (Manifold.Orientation.euclidean 1).Preserves
    Manifold.lineOrientation fun v : EuclideanSpace ℝ (Fin 1) => v 0 := fun v => by
  have hd : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun v : EuclideanSpace ℝ (Fin 1) => v 0) v =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).fderiv
  have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    (finrank_self ℝ) (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ)
    ?_ rfl ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · rw [hd]
    exact hdet.symm ▸ one_pos

/-- The identification keeps the counterclockwise orientation. -/
theorem preserves_circleEquiv :
    (Manifold.sphereOrientation 1).Preserves Surface.circleOrientation circleEquiv := fun u => by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (circleEquiv u)
  let γ : EuclideanSpace ℝ (Fin 1) → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun v => circleEquiv.symm (Circle.exp (v 0))
  have hp : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff
  have hγ : ContMDiff (𝓡 1) (𝓡 1) ∞ γ :=
    circleEquiv.symm.contMDiff.comp (contMDiff_circleExp.comp hp)
  have hu : γ (EuclideanSpace.single 0 t) = u := by
    show circleEquiv.symm (Circle.exp _) = u
    rw [PiLp.single_apply, if_pos rfl, ht, Diffeomorph.symm_apply_apply]
  have h₁ : (Manifold.Orientation.euclidean 1).PreservesAt (Manifold.sphereOrientation 1) γ
      (EuclideanSpace.single 0 t) := by
    have hc : (fun v => (γ v : EuclideanSpace ℝ (Fin 2))) = fun v : EuclideanSpace ℝ (Fin 1) =>
        Real.cos (v 0) • EuclideanSpace.single 0 1 +
          Real.sin (v 0) • EuclideanSpace.single 1 1 := by
      funext v
      show circleVector (Circle.exp (v 0)) = _
      ext i
      fin_cases i <;> simp [circleVector, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    have hd := (((Real.hasDerivAt_cos t).smul_const
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))).add
        ((Real.hasDerivAt_sin t).smul_const
          (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)))).hasFDerivAt
    have hd' := HasFDerivAt.comp (f := fun v : EuclideanSpace ℝ (Fin 1) => v 0)
      (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) (by simpa using hd)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hu' : (γ (EuclideanSpace.single 0 t) : EuclideanSpace ℝ (Fin 2)) =
        Real.cos t • EuclideanSpace.single 0 1 + Real.sin t • EuclideanSpace.single 1 1 := by
      have := congrFun hc (EuclideanSpace.single 0 t)
      simpa using this
    have hf : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 1) => Real.cos (v 0) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + Real.sin (v 0) • EuclideanSpace.single 1 1)
        (EuclideanSpace.single 0 t) = _ := hd'.fderiv
    rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 1
      (hγ.mdifferentiableAt (by simp)), hc, hu', hf, Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, ← sq]
  rw [← hu]
  refine Manifold.Orientation.PreservesAt.of_comp_right h₁ ?_
    (circleEquiv.contMDiff.mdifferentiableAt (by simp)) (hγ.mdifferentiableAt (by simp))
  have h₂ : circleEquiv ∘ γ = Circle.exp ∘ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    funext fun v => Diffeomorph.apply_symm_apply _ _
  rw [h₂]
  exact Manifold.Orientation.PreservesAt.comp (Surface.preserves_circleExp _)
    (preserves_apply_zero _) (contMDiff_circleExp.mdifferentiableAt (n := ∞) (by simp))
    (hp.mdifferentiableAt (by simp))

end Published2.Links.HandleCalculus
