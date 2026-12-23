/-
The diffeomorphisms of the 3-sphere induced by linear automorphisms of four-space.
-/
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.SphereTangent
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Linear maps on directions

A linear automorphism of `ℝ⁴` moves the directions by a diffeomorphism of the 3-sphere, which
depends smoothly on the automorphism and keeps the orientation when the determinant is positive.

## Main definitions and results

* `Lasagna.GlTwo.dirDiffeo A`: the diffeomorphism.
* `Lasagna.GlTwo.preserves_dirDiffeo`: orientation.
* `Lasagna.GlTwo.contMDiff_dirDiffeo`, `Lasagna.GlTwo.contMDiff_dirDiffeo_symm`: families.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric Module

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

local instance fact_finrank_four : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The direction of the image of a direction under a linear automorphism. -/
def dirMap (A : E4 ≃L[ℝ] E4) (x : S3) : S3 :=
  ⟨‖A x‖⁻¹ • A x, mem_sphere_zero_iff_norm.2 <| by
    have h : A (x : E4) ≠ 0 := fun h => by
      have := mem_sphere_zero_iff_norm.1 x.2
      simp [A.map_eq_zero_iff.1 h] at this
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem apply_coe_ne_zero (A : E4 ≃L[ℝ] E4) (x : S3) : A (x : E4) ≠ 0 := fun h => by
  have := mem_sphere_zero_iff_norm.1 x.2
  simp [A.map_eq_zero_iff.1 h] at this

theorem dirMap_symm (A : E4 ≃L[ℝ] E4) (x : S3) : dirMap A.symm (dirMap A x) = x := by
  refine Subtype.ext ?_
  have h : (0 : ℝ) < ‖A (x : E4)‖ := norm_pos_iff.2 (apply_coe_ne_zero A x)
  simp only [dirMap, map_smul, ContinuousLinearEquiv.symm_apply_apply, norm_smul, norm_inv,
    norm_norm, mem_sphere_zero_iff_norm.1 x.2, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ h.ne', one_smul]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem contMDiff_dirMap {A : P → E4 ≃L[ℝ] E4} (hA : ContDiff ℝ ∞ fun p => (A p : E4 →L[ℝ] E4)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => dirMap (A q.1) q.2 := by
  refine ContMDiff.codRestrict_sphere
    (f := fun q : P × S3 => ‖A q.1 (q.2 : E4)‖⁻¹ • A q.1 (q.2 : E4)) ?_
    fun q => (dirMap (A q.1) q.2).2
  intro q
  have h : ContDiffAt ℝ ∞ (fun x : P × E4 => ‖A x.1 x.2‖⁻¹ • A x.1 x.2) (q.1, (q.2 : E4)) := by
    have h1 : ContDiff ℝ ∞ fun x : P × E4 => A x.1 x.2 :=
      (hA.comp contDiff_fst).clm_apply contDiff_snd
    exact ((h1.contDiffAt.norm ℝ (apply_coe_ne_zero _ _)).inv
      (norm_ne_zero_iff.2 (apply_coe_ne_zero _ _))).smul h1.contDiffAt
  exact h.contMDiffAt.comp (f := fun q : P × S3 => (q.1, (q.2 : E4))) q
    ((contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)) q)

theorem contMDiff_dirMap_one (A : E4 ≃L[ℝ] E4) : ContMDiff (𝓡 3) (𝓡 3) ∞ (dirMap A) := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => dirMap A q.2 :=
    contMDiff_dirMap (A := fun _ => A) contDiff_const
  have hi : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun x : S3 => ((0 : ℝ), x) :=
    contMDiff_const.prodMk contMDiff_id
  exact ContMDiff.comp (g := fun q : ℝ × S3 => dirMap A q.2) (f := fun x : S3 => ((0 : ℝ), x)) h hi

/-- **The diffeomorphism of directions of a linear automorphism.** -/
def dirDiffeo (A : E4 ≃L[ℝ] E4) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := dirMap A
  invFun := dirMap A.symm
  left_inv := dirMap_symm A
  right_inv x := by simpa using dirMap_symm A.symm x
  contMDiff_toFun := contMDiff_dirMap_one A
  contMDiff_invFun := contMDiff_dirMap_one A.symm

theorem coe_dirDiffeo (A : E4 ≃L[ℝ] E4) (x : S3) :
    (dirDiffeo A x : E4) = ‖A x‖⁻¹ • A x := rfl

theorem contMDiff_dirDiffeo {A : P → E4 ≃L[ℝ] E4}
    (hA : ContDiff ℝ ∞ fun p => (A p : E4 →L[ℝ] E4)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => dirDiffeo (A q.1) q.2 :=
  contMDiff_dirMap hA

theorem contMDiff_dirDiffeo_symm {A : P → E4 ≃L[ℝ] E4}
    (hA : ContDiff ℝ ∞ fun p => (A p : E4 →L[ℝ] E4)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun q : P × S3 => (dirDiffeo (A q.1)).symm q.2 :=
  contMDiff_dirMap (A := fun p => (A p).symm) (contDiff_iff_contDiffAt.2 fun p => by
    simpa [comp_def] using (contDiffAt_map_inverse (A p)).comp p hA.contDiffAt)

/-- **A positive automorphism keeps the orientation of the directions.** -/
theorem preserves_dirDiffeo (A : E4 ≃L[ℝ] E4)
    (hA : 0 < LinearMap.det (A : E4 →L[ℝ] E4).toLinearMap) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (dirDiffeo A) := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  set y := dirDiffeo A x
  set c := ‖A (x : E4)‖⁻¹
  have hc : 0 < c := inv_pos.2 (norm_pos_iff.2 (apply_coe_ne_zero A x))
  set B : E4 →ₗ[ℝ] E4 := c • (A : E4 →L[ℝ] E4).toLinearMap
  set f : Dual ℝ E4 := c⁻¹ • (innerSL ℝ (x : E4)).toLinearMap ∘ₗ
    (A.symm : E4 →L[ℝ] E4).toLinearMap - (innerSL ℝ (y : E4)).toLinearMap
  have hy : (y : E4) = c • A (x : E4) := rfl
  have hxx : ⟪(x : E4), (x : E4)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have hfy : f y = 0 := by
    simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply]
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 y.2]
    simp [hy, real_inner_smul_right, hc.ne']
  set M : E4 →ₗ[ℝ] E4 := LinearMap.transvection f (y : E4) ∘ₗ B
  have hMv : ∀ v, M v = c • A v + (⟪(x : E4), v⟫ - ⟪(y : E4), c • A v⟫) • (y : E4) := fun v => by
    simp [M, B, f, LinearMap.transvection.apply, real_inner_smul_right]
    rw [smul_smul]
    congr 1
    field_simp
  have hd := ((dirDiffeo A).contMDiff x).mdifferentiableAt (by simp)
  have hlin : ∀ v, mvfderiv (𝓡 3) (Subtype.val : S3 → E4) y (mfderiv (𝓡 3) (𝓡 3) (dirDiffeo A) x v)
      = M (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x v) := fun v => by
    have h1 := Manifold.mvfderiv_comp_mfderiv
      ((contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero) hd
    have hA' : HasFDerivAt (fun u : E4 => A u) (A : E4 →L[ℝ] E4) (x : E4) := A.hasFDerivAt
    have hn := (hasStrictFDerivAt_norm_sq (A (x : E4))).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (apply_coe_ne_zero A x))) |>.comp (x : E4) hA'
    simp only [Real.sqrt_sq (norm_nonneg _)] at hn
    have hN : HasFDerivAt (fun u : E4 => ‖A u‖⁻¹ • A u) _ (x : E4) :=
      ((hasDerivAt_inv (norm_ne_zero_iff.2 (apply_coe_ne_zero A x))).comp_hasFDerivAt (x : E4)
        hn).smul hA'
    set u : E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x v
    have hu : ⟪(x : E4), u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 <| by
      rw [← range_mvfderiv_subtypeVal (n := 3) x]
      exact ⟨v, rfl⟩
    have h3 : (mfderiv (𝓡 3) 𝓘(ℝ, E4) (fun u : S3 => ‖A (u : E4)‖⁻¹ • A (u : E4)) x v : E4) =
        M u := by
      rw [Manifold.mfderiv_comp_coe_sphere (n := 3) (fun u : E4 => ‖A u‖⁻¹ • A u) x
        hN.differentiableAt]
      show fderiv ℝ (fun u : E4 => ‖A u‖⁻¹ • A u) (x : E4) u = M u
      rw [hN.fderiv, hMv, hu, hy]
      simp [c, real_inner_smul_left, real_inner_smul_right, smul_smul]
      module
    exact (congrArg (fun L => L v) h1).symm.trans h3
  have hMdet : 0 < LinearMap.det M := by
    rw [LinearMap.det_comp, LinearMap.transvection.det, hfy, add_zero, one_mul, LinearMap.det_smul]
    exact mul_pos (pow_pos hc _) hA
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) (dirDiffeo A) x) := fun v w h => by
    have h1 := hlin v
    rw [h, hlin w] at h1
    exact injective_mvfderiv_subtypeVal_sphere x (LinearMap.equivOfDetNeZero M hMdet.ne' |>.injective
      h1.symm)
  let Df : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (dirDiffeo A) x
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofInjectiveEndo (Df : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
  let A' : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) y := A₀
  refine ⟨A', fun v => rfl, ?_⟩
  exact (Manifold.map_sphereOrientation_eq_iff 3 x y A' M (by
    rw [hMv, hxx, ← hy, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 y.2]
    simp) hlin).2 hMdet

end Lasagna.GlTwo

end
