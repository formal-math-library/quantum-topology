/-
Pulling an oriented based parametrisation of a circle X-manifold back along an X-homeomorphism.
-/
import Canon.Lemmas.HQFT.Loop.StdParam

/-!
# Parametrisations pull back along X-homeomorphisms

An X-homeomorphism `e : M → N` of circle X-manifolds preserves orientations and base points, so
an oriented based parametrisation `d` of `N` gives the oriented based parametrisation
`e⁻¹ ∘ d` of `M`.

## Main statements

* `HQFT.Model.apply_zero_eq_det_mul`: in dimension one a linear map multiplies the coordinate by
  its determinant.
* `HQFT.Model.exists_circleParam_comp`: a parametrisation `c` of `M` with `e ∘ c = d`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

open Canon.Models.Annulus Bordism.HQFTBridge FundamentalGroup

universe u v

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- In dimension one a linear map multiplies the coordinate by its determinant. -/
theorem apply_zero_eq_det_mul (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
    (v : EuclideanSpace ℝ (Fin 1)) : A v 0 = LinearMap.det A.toLinearMap * v 0 := by
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    fin_cases i
    simp
  have hdet : LinearMap.det A.toLinearMap = A (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, Matrix.det_fin_one]
    simp [LinearMap.toMatrix_apply]
  rw [hdet]
  conv_lhs => rw [hv]
  rw [map_smul]
  simp [mul_comm]

/-- An oriented based parametrisation of a circle X-manifold pulls back along an
X-homeomorphism. -/
theorem exists_circleParam_comp {M N : XManifold.{u} X x 1} (e : M.XHomeomorph N)
    (d : N.CircleParam) : ∃ c : M.CircleParam, ∀ t, e.toDiffeomorph (c.toFun t) = d.toFun t := by
  have hcomp : ∀ t, e.toDiffeomorph (e.toDiffeomorph.symm (d.toFun t)) = d.toFun t :=
    fun t => e.toDiffeomorph.apply_symm_apply _
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t => e.toDiffeomorph.symm (d.toFun t) :=
    e.toDiffeomorph.symm.contMDiff.comp d.contMDiff
  refine ⟨{
    toFun := fun t => e.toDiffeomorph.symm (d.toFun t)
    contMDiff := hsmooth
    periodic := fun t => congrArg e.toDiffeomorph.symm (d.periodic t)
    injOn := fun s hs t ht h => d.injOn hs ht (e.toDiffeomorph.symm.injective h)
    surjective := e.toDiffeomorph.symm.surjective.comp d.surjective
    basepoint_mem := by
      have h : d.toFun 0 ∈ e.toDiffeomorph '' M.basepoints := by
        rw [e.image_basepoints]
        exact d.basepoint_mem
      obtain ⟨p, hp, hpe⟩ := h
      rw [← hpe, e.toDiffeomorph.symm_apply_apply]
      exact hp
    orientation := fun t => ?_ }, hcomp⟩
  set c : ℝ → M.M := fun t => e.toDiffeomorph.symm (d.toFun t) with hc
  have hd : d.toFun = e.toDiffeomorph ∘ c := funext fun s => (hcomp s).symm
  have hce : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) c t := (hsmooth.mdifferentiable (by simp)) t
  have hee : MDifferentiableAt (𝓡 1) (𝓡 1) e.toDiffeomorph (c t) :=
    (e.toDiffeomorph.contMDiff.mdifferentiable (by simp)) (c t)
  have hchain : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) d.toFun t =
      (mfderiv (𝓡 1) (𝓡 1) e.toDiffeomorph (c t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c t) := by
    rw [hd]
    exact mfderiv_comp t hee hce
  have h1 := d.orientation t
  have h2 := e.isPreserving (c t)
  rw [hcomp t] at h2
  rw [hchain] at h1
  change 0 < ((N.orientation.sign (d.toFun t) : ℤ) : ℝ) *
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) e.toDiffeomorph (c t))
      ((show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c t) 1) 0 at h1
  rw [apply_zero_eq_det_mul] at h1
  rw [Units.val_mul, Int.cast_mul] at h2
  have hb : ((N.orientation.sign (d.toFun t) : ℤ) : ℝ) * ((N.orientation.sign (d.toFun t) : ℤ) : ℝ)
      = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h := mul_pos h1 h2
  rw [show ∀ a b D y : ℝ, b * (D * y) * (a * b * D) = a * y * (D * D) * (b * b) from
    fun a b D y => by ring, hb, mul_one] at h
  have hD : LinearMap.det (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
      mfderiv (𝓡 1) (𝓡 1) e.toDiffeomorph (c t)).toLinearMap ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2
    exact lt_irrefl _ h2
  exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hD)).1 h

end HQFT.Model

end
