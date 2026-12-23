/-
A flow twisted by an isotopy of the surface between its graphs.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.SharedSurface
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Moves.CollarTwist

/-!
# Twisted flows

An isotopy of the surface between the graphs of a flow twists the flow between the heights zero and
one.  The new flow has the same zeros and the same graphs.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_twist`.
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold collarTwistMap)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M} {U : Set M.carrier}

/-- Branches end at sources and sinks if they do so for a flow with the same zeros that is equal
near the graphs. -/
theorem hasBranchesToExtrema_of_eqOn (hH : H.HasBranchesToExtrema) (hz : H'.zeros = H.zeros)
    (hU : IsOpen U) (hl : H.lowGraph ⊆ U) (hh : H.highGraph ⊆ U) (hf : EqOn H'.field H.field U) :
    H'.HasBranchesToExtrema := by
  have key : ∀ {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M} {U : Set M.carrier},
      H.HasBranchesToExtrema → H'.zeros = H.zeros → IsOpen U → H.lowGraph ⊆ U →
      EqOn H'.field H.field U → ∀ x, ∀ q ∈ H'.zeros 1, x ≠ q →
      Tendsto (fun t => H'.flow t x) atTop (𝓝 q) →
        ∃ p ∈ H'.zeros 0, Tendsto (fun t => H'.flow t x) atBot (𝓝 p) :=
    fun {M H H' U} hH hz hU hl hf x q hq hne hlim => by
      have hx : x ∈ H.lowGraph := lowGraph_eq_of_eqOn hz hU hl hf ▸ .inr ⟨q, hq, hlim⟩
      rw [funext (flow_eq_of_mem_lowGraph hl hf hx)] at hlim ⊢
      rw [hz] at hq ⊢
      exact hH.1 x q hq hne hlim
  refine ⟨key hH hz hU hl hf, fun x q hq hne hlim => ?_⟩
  have hzr : H'.reverse.zeros = H.reverse.zeros := by simp only [LinearZeroFlow.reverse, hz]
  obtain ⟨p, hp, h⟩ := key (H := H.reverse) (H' := H'.reverse) hH.reverse hzr hU
    (H.lowGraph_reverse.trans_subset hh) (fun x hx => congrArg Neg.neg (hf hx)) x q
    (by rwa [H'.reverse_zeros (by omega)]) hne (H'.tendsto_reverse_atTop_iff.2 hlim)
  rw [H'.reverse_zeros (by omega)] at hp
  exact ⟨p, hp, H'.tendsto_reverse_atBot_iff.1 h⟩

/-- **A flow twisted by an isotopy of the surface between its graphs.** -/
theorem IsFlowCollar.exists_twist {X : Type*} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {C : X × ℝ → M.carrier}
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) (hH : H.HasBranchesToExtrema)
    {Φ : ℝ → (X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × X => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × X => (Φ p.1).symm p.2)
    (h0 : ∀ z, Φ 0 z = z) {K : Set X} (hK : IsCompact K) (hfix : ∀ t, ∀ z ∉ K, Φ t z = z) :
    ∃ H' : LinearZeroFlow M, H'.zeros = H.zeros ∧ H'.HasBranchesToExtrema ∧
      IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' (C ∘ collarTwistMap Φ hΦ hΦ') ∧
      EqOn H'.field H.field (C '' (K ×ˢ Icc (0 : ℝ) 1))ᶜ := by
  obtain ⟨H', hz, hcol, -, hf, -⟩ := LinearZeroFlow.exists_twist (L := H) (hΦ := hΦ) (hΦ' := hΦ')
    hC.injective hC.flow_collar hfix hK hC.isLocalDiffeomorph h0
  have hU : IsOpen (C '' (K ×ˢ Icc (0 : ℝ) 1))ᶜ :=
    ((hK.prod isCompact_Icc).image hC.continuous).isClosed.isOpen_compl
  have hl : H.lowGraph ⊆ (C '' (K ×ˢ Icc (0 : ℝ) 1))ᶜ := fun x hx h =>
    (hC.mem_range_iff.1 (image_subset_range _ _ h)).1 hx
  have hh : H.highGraph ⊆ (C '' (K ×ˢ Icc (0 : ℝ) 1))ᶜ := fun x hx h =>
    (hC.mem_range_iff.1 (image_subset_range _ _ h)).2 hx
  refine ⟨H', hz, hasBranchesToExtrema_of_eqOn hH hz hU hl hh hf, ⟨fun z => ?_,
    hC.injective.comp (collarTwistMap Φ hΦ hΦ').injective, ?_, hcol⟩, hf⟩
  · exact ((collarTwistMap Φ hΦ hΦ').isLocalDiffeomorph z).comp (K := 𝓡 3) (P := M.carrier)
      (hC.isLocalDiffeomorph _)
  · have hs : Surjective (collarTwistMap Φ hΦ hΦ') := (collarTwistMap Φ hΦ hΦ').surjective
    rw [hs.range_comp, hC.range_eq,
      lowGraph_eq_of_eqOn hz hU hl hf, highGraph_eq_of_eqOn hz hU hh hf]

end FurtherProofs.TautFoliation

end
