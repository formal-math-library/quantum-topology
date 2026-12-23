/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Multiples
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesMul
import Canon.Lemmas.FurtherProofs.PushForward.StablePush

/-!
# Push-forwards in multiples of a multiple

A class that is a push-forward of functions after multiplication with a twisting of a point stays
one if it is first multiplied by the class of the trivial representation in another such twisting.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.comap`: pull-backs of multiples.
* `KTheory.CompactOperatorBundle.IsStablePush.mul`: multiples of push-forwards.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G W X X' Y₀ H H₀ H' P P' Q₀ : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q₀] [MulAction G Q₀] {τ : CompactOperatorBundle G X H P}

/-- **Products with classes of a point pull back.** -/
theorem Pairing.IsProduct.comap [TopologicalSpace Y₀] [Unique Y₀] [MulAction G Y₀]
    [ContinuousSMul G Y₀] {σ₀ : CompactOperatorBundle G Y₀ H₀ Q₀}
    {τ' : CompactOperatorBundle G X H' P'} {ν : Pairing τ σ₀ τ' EquivariantMap.fst}
    {x : equivariantK0 τ.action}
    {y : equivariantK0 σ₀.action} {z : equivariantK0 τ'.action} (h : ν.IsProduct x y z)
    (b : EquivariantMap G X' X) (hb : IsProperMap b.1) :
    (ν.comap b).IsProduct (τ.pullbackK0 b hb x) y (τ'.pullbackK0 b hb z) := by
  have hm : IsPairingMap ν (ν.comap b) (τ.pullbackSection b hb) (NonUnitalAlgHom.id ℂ _)
      (τ'.pullbackSection b hb) := isPairingMap_of_comp (F₂ := id) rfl rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have h' := h.map hm (Homeomorph.prodUnique X' Y₀).isHomeomorph (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl
  rwa [map_sectionUnitMap_id] at h'

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
  {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q₀}
  {τ' : CompactOperatorBundle G X H P'}

/-- **Push-forwards in multiples of a twisting** are push-forwards in multiples of each of its
multiples. -/
theorem IsStablePush.mul {J : EquivariantMap G W X} {hJ : IsOpenEmbedding J.1} {u z}
    (h : τ.IsStablePush hJ u z) (hu : u ∈ (trivialTwisting G W ℂ).twistedK)
    (ν : Pairing τ σ₀ τ' EquivariantMap.fst) {c₀ : equivariantK0 σ₀.action}
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    {z' : equivariantK0 τ'.action} (hz' : ν.IsProduct z c₀ z') : τ'.IsStablePush hJ u z' := by
  obtain ⟨Q₁, _, _, σ₁, c₁, R₁, _, _, τ₁, ν₁, D₁, z₁, hc₁, hz₁, hD₁⟩ := h
  have hX : IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨R₂, _, _, τ₂, ⟨ν₂⟩⟩ := exists_pairing_of_tensor τ' σ₁ ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hX
  obtain ⟨ν', hν'⟩ := Pairing.exists_exchange ν ν₂ ν₁ (g' := EquivariantMap.fst) hX hX hX hX
    fun _ _ _ => rfl
  obtain ⟨D₂, hD₂⟩ := D₁.exists_mul hJ hc₀ ν'
  obtain ⟨z₂, hz₂⟩ := (ν₂.existsUnique_isProduct hX hz'.augmentation_product
    hc₁.augmentation_eq_zero).exists
  exact ⟨Q₁, _, _, σ₁, c₁, R₂, _, _, τ₂, ν₂, D₂, z₂, hc₁, hz₂, hD₂ hu hD₁ (hν' hz' hz₂ hz₁)⟩

end KTheory.CompactOperatorBundle
