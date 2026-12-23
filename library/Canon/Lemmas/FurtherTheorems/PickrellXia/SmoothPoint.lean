/-
The tangent vectors of parametrisations at smooth points of the space of representations.
-/
import Canon.Lemmas.Goldman.Symplectic.Parametrization

/-!
# Smooth points and parametrisations

A smooth point of the space of representations of a surface group has one local parametrisation
to which every cocycle is tangent; then this holds for all local parametrisations through it.

## Main results

* `FurtherTheorems.PickrellXia.exists_paramVariation_eq_of_isSmoothPoint`
-/

open Set Filter LieGroup.ChartCalculus TopologicalSpace Goldman
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(𝕜, E) ∞ G] {π : Type*} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g) {n : ℕ}
  {V : Opens (EuclideanSpace 𝕜 (Fin n))} {ψ : V → (π →* G)}
  (hψ : IsLocalParametrization 𝓘(𝕜, E) ψ)

include e hψ in
/-- **At a smooth point every cocycle is tangent** to every local parametrisation. -/
theorem exists_paramVariation_eq_of_isSmoothPoint (x : V) (hx : IsSmoothPoint 𝓘(𝕜, E) (ψ x))
    {u : π → E} (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (ψ x a) (u b)) :
    ∃ v, ∀ γ, paramVariation (E := E) ψ x v γ = u γ := by
  obtain ⟨m, V', ρ, hρ, y, hy, htan⟩ := hx
  obtain ⟨w, hw⟩ := htan u fun a b =>
    (hu a b).trans (congrArg (fun t : E => u a + t) (adRepresentation_apply (ψ x a) (u b)).symm)
  obtain ⟨τ, hτ, hτy, hev⟩ := hψ.exists_contDiffAt_factor e
    (fun γ => hρ.contMDiffAt_extendParam γ y) x (by rw [extendParam_coe, hy])
  refine ⟨fderiv 𝕜 τ y w, fun γ => ?_⟩
  have hsm := hρ.contMDiffAt_extendParam γ y
  have h1 : paramVariation (E := E) ψ x (fderiv 𝕜 τ y w) γ =
      rightLogDeriv 𝓘(𝕜, E) (fun z => extendParam ρ z γ) y w := by
    rw [rightLogDeriv_congr 𝓘(𝕜, E) (x := fun z => extendParam ρ z γ)
        (y := fun z => extendParam ψ (τ z) γ) (hev.mono fun z hz => by simp [hz.2]),
      rightLogDeriv_comp 𝓘(𝕜, E) (y := fun z => extendParam ψ z γ)
        (hτy.symm ▸ hψ.contMDiffAt_extendParam γ x) (hτ.differentiableAt (by simp)), hτy]
    rfl
  have hg : ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, E) ∞
      (fun z => extendParam ρ z γ * (ψ x γ)⁻¹) (y : EuclideanSpace 𝕜 (Fin m)) :=
    hsm.mul contMDiffAt_const
  have hc := mfderiv_comp_apply (I' := 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))) (I'' := 𝓘(𝕜, E)) y
    (hg.mdifferentiableAt (by simp)) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    w
  have hf : (fun z => extendParam ρ z γ * (ψ x γ)⁻¹) ∘ Subtype.val =
      fun z : V' => ρ z γ * (ψ x γ)⁻¹ := by
    funext z
    simp
  rw [mfderiv_opens_val, hf] at hc
  have h2 := DFunLike.congr_fun (mfderiv_mul_inv_eq_rightLogDeriv 𝓘(𝕜, E) hsm) w
  rw [extendParam_coe, hy] at h2
  exact h1.trans (h2.symm.trans (hc.symm.trans (hw γ).symm))

end FurtherTheorems.PickrellXia
