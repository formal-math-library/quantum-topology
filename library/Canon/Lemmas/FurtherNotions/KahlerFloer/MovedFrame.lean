/-
Simply connected, stably framed submanifolds moved by Hamiltonian flows.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Finiteness
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Frames

/-!
# Submanifolds moved by a flow

The isotopy of Floer data keeps simply connected submanifolds simply connected and stably framed
ones stably framed.

## Main results

* `FurtherNotions.KahlerFloer.simplyConnectedSpace_flow`, `FurtherNotions.KahlerFloer.isStablyFramed_flow`
-/

open Set Function EmbeddedKahler SeidelSmith
open FurtherTheory.SymplecticKhovanov (isSubmanifold_image)
open scoped ContDiff Manifold

namespace FurtherNotions.KahlerFloer

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- Diffeomorphisms of the ambient space carry stable frames along. -/
theorem isStablyFramed_image [FiniteDimensional ℂ E] {L : Set E} (hc : IsCompact L)
    (hL : HigherBord.IsSubmanifold d L) {f g : E → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) (h : IsStablyFramed d L) : IsStablyFramed d (f '' L) := by
  obtain ⟨a, ha, haL⟩ := h
  have hi : ∀ y, Injective (fderiv ℝ f y) := fun y v w hvw => by
    have h1 := ((hg.differentiable (by simp) (f y)).hasFDerivAt.comp y
      (hf.differentiable (by simp) y).hasFDerivAt).unique
        (hgf.comp_eq_id ▸ hasFDerivAt_id y)
    have h2 := fun v => (DFunLike.congr_fun h1 v).symm
    exact (h2 v).trans ((congrArg (fderiv ℝ g (f y)) hvw).trans (h2 w).symm)
  have ht := (isSubmanifold_image hc hL hf hgf.injective.injOn fun y _ v _ hv =>
    hi y (hv.trans (map_zero _).symm)).2
  have hfd : ContDiff ℝ ∞ fun y => fderiv ℝ f (g y) :=
    (hf.fderiv_right (m := ∞) (by simp)).comp hg
  refine ⟨fun y => ((fderiv ℝ f (g y)).prodMap (.id ℝ (Fin 2 → ℝ))).comp (a (g y)), ?_, ?_⟩
  · exact ((ContinuousLinearMap.prodMapL ℝ E E (Fin 2 → ℝ) (Fin 2 → ℝ)).contDiff.comp
      (hfd.prodMk contDiff_const)).clm_comp (ha.comp hg)
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : BijOn (Prod.map (fderiv ℝ f y) id) {v : E × (Fin 2 → ℝ) | v.1 ∈ tangent L y}
        {v | v.1 ∈ tangent (f '' L) (f y)} := by
      rw [ht y hy]
      refine ⟨fun v hv => Submodule.mem_map_of_mem hv, ((hi y).prodMap injective_id).injOn, ?_⟩
      rintro ⟨_, w⟩ ⟨v, hv, rfl⟩
      exact ⟨(v, w), hv, rfl⟩
    simp only [hgf y]
    exact h1.comp (haL y hy)

variable {Y L₀ L₁ : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ₀ θ₁ : E → ℝ}
  (D : FloerData Y η L₀ θ₀ L₁ θ₁)

/-- The isotopy is a diffeomorphism of the ambient space along the second submanifold. -/
theorem exists_eqOn_flow_one : ∃ f g : E → E, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
    LeftInverse g f ∧ RightInverse g f ∧ f '' L₁ = D.flow 1 '' L₁ := by
  have := D.finiteDimensional
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΦΘ⟩ := exists_eqOn_flow D.isKahlerEmbedding
    (D.range_eq.symm ▸ D.isHamiltonianFlow :
      IsHamiltonianFlow (range D.ι) D.hamiltonian D.flow) D.isCompact_snd
    (D.range_eq.symm ▸ D.isGradedLagrangian_snd.1)
  have hs : ∀ s t, ContDiff ℝ ∞ (Θ s t) := fun s t =>
    hΘ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  exact ⟨Θ 0 1, Θ 1 0, hs 0 1, hs 1 0, fun y => by rw [hΘt, hΘ0], fun y => by rw [hΘt, hΘ0],
    image_congr fun y hy => (hΦΘ y hy 1 (right_mem_Icc.2 zero_le_one)).symm⟩

/-- **The isotopy keeps simply connected submanifolds simply connected.** -/
theorem simplyConnectedSpace_flow [SimplyConnectedSpace L₁] :
    SimplyConnectedSpace ↥(D.flow 1 '' L₁) := by
  obtain ⟨f, g, hf, hg, hgf, hfg, h⟩ := exists_eqOn_flow_one D
  let e : E ≃ₜ E := ⟨⟨f, g, hgf, hfg⟩, hf.continuous, hg.continuous⟩
  have := (e.image L₁).symm.toHomotopyEquiv.simplyConnectedSpace
  rwa [← h]

/-- **The isotopy keeps stably framed submanifolds stably framed.** -/
theorem isStablyFramed_flow (h : IsStablyFramed d L₁) : IsStablyFramed d (D.flow 1 '' L₁) := by
  have := D.finiteDimensional
  obtain ⟨f, g, hf, hg, hgf, -, hfL⟩ := exists_eqOn_flow_one D
  exact hfL ▸ isStablyFramed_image D.isCompact_snd D.isGradedLagrangian_snd.2.1 hf hg hgf h

end FurtherNotions.KahlerFloer
