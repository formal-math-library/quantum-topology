/-
The outward vector of the disc at a point of the unit circle.
-/
import Canon.Lemmas.Links3.Bordism.ClosedDisc

/-!
# The outward vector of the disc

The velocity with which the collar of the disc leaves it at a point `u` of the unit circle is
`u / π`.

## Main result

* `Published3.Links.ClosedDisc.mfderiv_discVal_outCollar`
-/

open scoped Manifold ContDiff
open BordismB Manifold

namespace Published3.Links.ClosedDisc

/-- The velocity with which the collar leaves the disc at the point `u` of the unit circle is
`u / π`. -/
theorem mfderiv_discVal_outCollar (u : Circle) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) discVal (disc.outCollar (halfLineMk 0, u))
      (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) disc.outCollar (halfLineMk 0, u)
        (-EuclideanSpace.single 0 1, 0)) = Real.pi⁻¹ • (u : ℂ) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let G (s : ℝ) : ℂ := (1 - Real.arctan s / Real.pi) • (u : ℂ)
  let L : ℝ →L[ℝ] ℂ :=
    ContinuousLinearMap.toSpanSingleton ℝ (-(1 / (1 + (0 : ℝ) ^ 2) / Real.pi) • (u : ℂ))
  have hG : HasFDerivAt G L (halfLineCoord (halfLineMk 0)) := by
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact ((((Real.hasDerivAt_arctan 0).div_const Real.pi).const_sub 1).smul_const
      (u : ℂ)).hasFDerivAt
  have h1 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℂ) (G ∘ halfLineCoord) (halfLineMk 0)
      (L.comp (EuclideanSpace.proj (0 : Fin 1))) :=
    hG.hasMFDerivAt.comp (halfLineMk 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.hasMFDerivAt.comp (halfLineMk 0)
        (ModelWithCorners.hasMFDerivAt (𝓡∂ 1)))
  have h2 := ((discVal_spec.1.isSmoothDomain.contMDiff.mdifferentiable (by simp)
    (disc.outCollar (halfLineMk 0, u))).hasMFDerivAt).comp (halfLineMk 0)
    (((disc.isLocalDiffeomorph_outCollar (halfLineMk 0, u)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (halfLineMk 0)
        ((mdifferentiableAt_id (I := 𝓡∂ 1)).prodMk (mdifferentiableAt_const (c := u))).hasMFDerivAt)
  have h3 : G ∘ halfLineCoord = discVal ∘ disc.outCollar ∘ fun t => (t, u) :=
    funext fun t => ((discVal_spec.2.2 (t, u)).trans (Complex.real_smul).symm).symm
  rw [h3] at h1
  have h4 : mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 1)) (fun t => (t, u)) (halfLineMk 0) (-e) = (-e, 0) := by
    rw [mfderiv_prod_left]
    rfl
  have h5 : L ((-e) 0) = Real.pi⁻¹ • (u : ℂ) := by
    rw [ContinuousLinearMap.toSpanSingleton_apply]
    simp [e]
  exact (congrArg (fun w => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) discVal _
    (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) disc.outCollar (halfLineMk 0, u) w)) h4.symm).trans
      ((congrArg (fun L => L (-e)) (hasMFDerivAt_unique h2 h1)).trans h5)

end Published3.Links.ClosedDisc
