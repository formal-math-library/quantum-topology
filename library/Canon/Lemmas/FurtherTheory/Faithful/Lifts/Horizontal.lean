/-
Local lifts of a map to circle bundles with connection take horizontal curves to horizontal curves.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.LocalLift
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Local lifts and horizontal curves

A local lift that preserves the connection takes horizontal curves to horizontal curves, and these
are determined by the curve below up to a constant rotation.

## Main results

* `FurtherTheory.Faithful.IsLiftPair.exists_angles_of_isHorizontalAt`: horizontal curves over a
  curve and over its image make the same angles with the local lift, up to a constant.
-/

open Set Filter Module QuantumRep.SUn
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E F P P' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace P'] [ChartedSpace F P']
  [IsManifold 𝓘(ℝ, F) ∞ P'] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P] [MulAction Circle P']
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  {π' : P' → M} {θ' : Π p : P', TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {φ : M → M}

variable (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  (h' : IsCircleConnection (E := E) (fun (t : ℝ) (p : P') => Circle.exp t • p) π' θ')
  (hd : finrank ℝ F = finrank ℝ E + 1)
include h hd

/-- A horizontal curve makes with any differentiable curve over the same curve of the base an angle
whose derivative is minus the connection form. -/
theorem IsCircleConnection.exists_angle_of_isHorizontalAt {c q : ℝ → P} {t : ℝ}
    (hc : ∀ᶠ s in 𝓝 t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, F) c s)
    (hq : ∀ᶠ s in 𝓝 t, IsHorizontalAt 𝓘(ℝ, F) θ q s) (hcq : ∀ᶠ s in 𝓝 t, π (c s) = π (q s)) :
    ∃ a : ℝ → ℝ, ∀ᶠ s in 𝓝 t, Circle.exp (a s) • c s = q s ∧
      HasDerivAt a (-θ (c s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c s (1 : ℝ))) s := by
  obtain ⟨a, ha⟩ := h.exists_angle_of_continuousAt (J := 𝓘(ℝ)) hd hc.self_of_nhds.continuousAt
    hq.self_of_nhds.1.continuousAt hcq
  refine ⟨a, ?_⟩
  filter_upwards [ha, ha.eventually_nhds, hc, hq] with s hs hs' h1 h2
  have h3 := hs.2.2 h1 h2.1
  refine ⟨hs.1, ?_⟩
  have h4 := h.form_smul h3 h1 (1 : ℝ)
  have h5 := form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ)) (hs'.mono fun s hs => hs.1) (1 : ℝ)
  have h6 : deriv a s + θ (c s) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) c s (1 : ℝ)) = 0 := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact (h5.symm.trans h4).symm.trans h2.2
  exact eq_neg_of_add_eq_zero_left h6 ▸ h3.differentiableAt.hasDerivAt

include h' in
/-- **Horizontal curves over a curve and over its image make the same angles with a local lift**, up
to a constant. -/
theorem IsLiftPair.exists_angles_of_isHorizontalAt {σ : M → P} {τ : M → P'} {Γ : ℝ → M}
    {q : ℝ → P} {q' : ℝ → P'} {t : ℝ}
    (hp : ∀ᶠ x in 𝓝 (Γ t), IsLiftPair E π θ π' θ' φ σ τ x)
    (hq : ∀ᶠ s in 𝓝 t, IsHorizontalAt 𝓘(ℝ, F) θ q s)
    (hq' : ∀ᶠ s in 𝓝 t, IsHorizontalAt 𝓘(ℝ, F) θ' q' s)
    (hπ : ∀ᶠ s in 𝓝 t, π (q s) = Γ s) (hπ' : ∀ᶠ s in 𝓝 t, π' (q' s) = φ (Γ s)) :
    ∃ (a : ℝ → ℝ) (k : ℝ), ∀ᶠ s in 𝓝 t, Circle.exp (a s) • σ (Γ s) = q s ∧
      Circle.exp (k + a s) • τ (Γ s) = q' s := by
  have hΓ : ∀ᶠ s in 𝓝 t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) Γ s := by
    filter_upwards [hπ.eventually_nhds, hq] with s hs h1
    exact ((h.contMDiff_proj.mdifferentiableAt (by simp)).comp s h1.1).congr_of_eventuallyEq
      (hs.mono fun s hs => hs.symm)
  have hpΓ := hΓ.self_of_nhds.continuousAt.eventually hp
  obtain ⟨a, ha⟩ := h.exists_angle_of_isHorizontalAt hd (c := fun s => σ (Γ s)) (by
      filter_upwards [hΓ, hpΓ] with s h1 h2
      exact (h2.contMDiffAt_section.mdifferentiableAt (by simp)).comp s h1) hq (by
    filter_upwards [hpΓ, hπ] with s h1 h2
    rw [h1.proj_section.self_of_nhds, h2])
  obtain ⟨b, hb⟩ := h'.exists_angle_of_isHorizontalAt hd (c := fun s => τ (Γ s)) (by
      filter_upwards [hΓ, hpΓ] with s h1 h2
      exact (h2.contMDiffAt_lift.mdifferentiableAt (by simp)).comp s h1) hq' (by
    filter_upwards [hpΓ, hπ'] with s h1 h2
    rw [h1.proj_lift.self_of_nhds, h2])
  obtain ⟨U, hU, hUo, htU⟩ := eventually_nhds_iff.1 (ha.and (hb.and (hΓ.and hpΓ)))
  have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ)) (s := fun s => b s - a s) hUo
    (fun s hs => ((hU s hs).2.1.2.sub (hU s hs).1.2).differentiableAt.mdifferentiableAt)
    (fun s hs => ?_) htU
  · refine ⟨a, b t - a t, ?_⟩
    filter_upwards [ha, hb, key] with s h1 h2 h3
    exact ⟨h1.1, by rw [← h3, sub_add_cancel, h2.1]⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hU s hs
    have e1 := ((h4.contMDiffAt_section.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      h3.hasMFDerivAt).mfderiv
    have e2 := ((h4.contMDiffAt_lift.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      h3.hasMFDerivAt).mfderiv
    have e3 := (congrArg (θ (σ (Γ s))) (DFunLike.congr_fun e1 (1 : ℝ))).trans
      ((h4.form_eq.self_of_nhds (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) Γ s (1 : ℝ))).trans
        (congrArg (θ' (τ (Γ s))) (DFunLike.congr_fun e2 (1 : ℝ))).symm)
    have h5 := h2.2.sub h1.2
    rw [show -θ' (τ (Γ s)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => τ (Γ s)) s (1 : ℝ)) -
      -θ (σ (Γ s)) (mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => σ (Γ s)) s (1 : ℝ)) = 0 from
        sub_eq_zero.2 (congrArg Neg.neg e3.symm)] at h5
    rw [mfderiv_eq_fderiv]
    exact h5.hasFDerivAt.fderiv.trans (ContinuousLinearMap.toSpanSingleton_zero ℝ)

end FurtherTheory.Faithful
