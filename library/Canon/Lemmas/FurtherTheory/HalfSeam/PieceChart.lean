/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.RegionPair

/-!
# A given chart of a piece, in the half-plane
-/

open UpperHalfPlane Topology Filter Set Surface.PointPush
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.FurtherTheory

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {κ : Type*}
  {c : κ → C(Circle, S)} {R : Set ℍ}

/-- **A chart of a piece of the surface** is a chart of each component over it. -/
theorem isPieceChart_comp [T2Space S] (hp : IsUniformization Δ p) (hR : IsOpen R)
    (hconn : IsPreconnected R) (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i))
    (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i)) {z₀ : ℍ} (hz₀ : z₀ ∈ R)
    {χ : OpenPartialHomeomorph S ℂ}
    (hs : χ.source = connectedComponentIn (⋃ i, range (c i))ᶜ (p z₀))
    (ht : χ.target = {0, 1}ᶜ) : IsPieceChart Δ R fun z => χ (p z) := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hpc := cov.continuous
  have hPR : ∀ z ∈ R, p z ∈ χ.source := fun z hz => hs ▸
    (hconn.image p hpc.continuousOn).subset_connectedComponentIn (mem_image_of_mem p hz₀)
      (by rintro _ ⟨w, hw, rfl⟩; exact hfree w hw) (mem_image_of_mem p hz)
  have hsub : ∀ x ∈ χ.source, x ∉ ⋃ i, range (c i) := fun x hx =>
    connectedComponentIn_subset _ _ (hs ▸ hx)
  have hmemt : ∀ w, w ∈ χ.target ↔ w ∈ twicePuncturedPlane := fun w => by rw [ht]; rfl
  have hiff : ∀ z ∈ R, ∀ w ∈ R, χ (p z) = χ (p w) ↔ p z = p w := fun z hz w hw =>
    χ.injOn.eq_iff (hPR z hz) (hPR w hw)
  refine ⟨fun z hz => (hmemt _).1 (χ.map_source (hPR z hz)),
    χ.continuousOn.comp hpc.continuousOn hPR,
    fun z hz w hw => (hiff z hz w hw).trans (hp.2.2.2 z w), ?_,
    fun A _ _ F F' hF hF' h a ha => DFunLike.coe_injective (cov.eq_of_comp_eq F.continuous
      F'.continuous (funext fun a => (hiff _ (hF a) _ (hF' a)).1 (h a)) a ha),
    fun K hK hKc => ?_, fun γ hγ z hz hγz w hw => ?_⟩
  · intro A _ _ _ f hf a₀ z hz hza
    have hft : ∀ a, f a ∈ χ.target := fun a => (hmemt _).2 (hf a)
    obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      ⟨fun a => χ.symm (f a), χ.continuousOn_symm.comp_continuous f.continuous hft⟩ a₀ z
      (by show p z = χ.symm (f a₀); rw [← hza, χ.left_inv (hPR z hz)])
    have hFa : ∀ a, p (F a) = χ.symm (f a) := congrFun hFp
    refine ⟨F, hF0, fun a => ⟨mem_of_isPreconnected hR hfr (isPreconnected_range F.continuous) (by
      rintro _ ⟨b, rfl⟩
      rw [hFa]
      exact hsub _ (χ.map_target (hft b))) ⟨z, hz, hF0 ▸ mem_range_self a₀⟩ (mem_range_self a), ?_⟩⟩
    show χ (p (F a)) = f a
    rw [hFa, χ.right_inv (hft a)]
  · have hKt : K ⊆ χ.target := fun w hw => (hmemt w).2 (hK hw)
    have hK'c : IsCompact (χ.symm '' K) := hKc.image_of_continuousOn (χ.continuousOn_symm.mono hKt)
    have heq : R ∩ (fun z => χ (p z)) ⁻¹' K = R ∩ p ⁻¹' (χ.symm '' K) := by
      ext z
      refine and_congr_right fun hz => ⟨fun h => ⟨_, h, χ.left_inv (hPR z hz)⟩, ?_⟩
      rintro ⟨w, hw, hwz⟩
      rwa [mem_preimage, ← hwz, χ.right_inv (hKt hw)]
    rw [heq]
    refine isClosed_of_closure_subset fun z hz => ?_
    have h₁ : p z ∈ χ.symm '' K := by
      have h := closure_mono inter_subset_right hz
      rwa [(hK'c.isClosed.preimage hpc).closure_eq] at h
    refine ⟨by_contra fun hzR => ?_, h₁⟩
    obtain ⟨w, hw, hwz⟩ := h₁
    exact hsub _ (χ.map_target (hKt hw)) (hwz ▸
      hfr z ⟨closure_mono inter_subset_left hz, fun h => hzR (interior_subset h)⟩)
  · exact mem_of_isPreconnected hR hfr (hconn.image _ (continuous_const_smul γ).continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; rw [hp.apply_smul hγ]; exact hfree v hv)
      ⟨γ • z, hγz, mem_image_of_mem _ hz⟩ (mem_image_of_mem _ hw)

end Teichmuller.FurtherTheory
