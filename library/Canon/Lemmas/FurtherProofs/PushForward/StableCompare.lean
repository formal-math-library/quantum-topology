/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesMul
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# Comparison of push-forwards in multiples

Two push-forwards that exist only after multiplication with twistings of a point are compared as
those in the twisting itself: in the product with both twistings of the point there are frames for
both, and multiplication with the class of the trivial representation is injective.

## Main results

* `KTheory.CompactOperatorBundle.IsStablePush.eq_smul`
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

variable {G V V' Z H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V']
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- **Push-forwards in multiples are compared as those in the twisting.** -/
theorem IsStablePush.eq_smul {J : EquivariantMap G V Z} {hJ : IsOpenEmbedding J.1}
    {J' : EquivariantMap G V' Z} {hJ' : IsOpenEmbedding J'.1} {u : ScalarK G V} {u' : ScalarK G V'}
    {ε : ℤ} (hu : u ∈ (trivialTwisting G V ℂ).twistedK)
    (hu' : u' ∈ (trivialTwisting G V' ℂ).twistedK)
    (hε : ∀ (P : Type) [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Z H P)
      (D : τ.PointFrames J) (D' : τ.PointFrames J') (z z' : equivariantK0 τ.action),
      D.IsPush hJ u z → D'.IsPush hJ' u' z' → z = ε • z')
    {P : Type} [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
    {z z' : equivariantK0 τ.action} (h : τ.IsStablePush hJ u z) (h' : τ.IsStablePush hJ' u' z') :
    z = ε • z' := by
  obtain ⟨Q₁, _, _, σ₁, c₁, R₁, _, _, τ₁, ν₁, D₁, z₁, hc₁, hz₁, hD₁⟩ := h
  obtain ⟨Q₂, _, _, σ₂, c₂, R₂, _, _, τ₂, ν₂, D₂, z₂, hc₂, hz₂, hD₂⟩ := h'
  have hc₁' := hc₁.augmentation_eq_zero
  have hc₂' := hc₂.augmentation_eq_zero
  have hfst : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (Z × WithTrivialAction G PUnit.{1}) Z).1 := (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨R, _, _, τ₁₂, ⟨μ⟩⟩ := exists_pairing_of_tensor τ₁ σ₂ ν₁.inner_tensor ν₁.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨ν, hν⟩ := Pairing.exists_exchange ν₁ μ ν₂ (g' := EquivariantMap.fst) hfst hfst hfst hfst
    fun _ _ _ => rfl
  obtain ⟨D, hD⟩ := D₁.exists_mul hJ hc₂ μ
  obtain ⟨D', hD'⟩ := D₂.exists_mul hJ' hc₁ ν
  obtain ⟨a, ha⟩ := (ν₁.existsUnique_isProduct hfst hz₂.augmentation_left hc₁').exists
  obtain ⟨w, hw⟩ := (μ.existsUnique_isProduct hfst hz₁.augmentation_product hc₂').exists
  obtain ⟨w', hw'⟩ := (μ.existsUnique_isProduct hfst ha.augmentation_product hc₂').exists
  have e : w = ε • w' := hε R τ₁₂ D D' w w' (hD hu hD₁ hw)
    (hD' hu' hD₂ (hν ha hw' hz₂))
  have e₁ : z₁ = ε • a := (existsUnique_isProduct_point μ hc₂ hw.augmentation_product).unique
    ⟨hw.augmentation_left, hw⟩ ⟨zsmul_mem hw'.augmentation_left ε, e ▸ hw'.zsmul_fst ε⟩
  exact (existsUnique_isProduct_point ν₁ hc₁ hz₁.augmentation_product).unique
    ⟨hz₁.augmentation_left, hz₁⟩ ⟨zsmul_mem ha.augmentation_left ε, e₁ ▸ ha.zsmul_fst ε⟩

end KTheory.CompactOperatorBundle

end
