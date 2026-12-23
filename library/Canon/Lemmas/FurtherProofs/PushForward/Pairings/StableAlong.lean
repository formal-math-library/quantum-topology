/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableProduct
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull

/-!
# Exterior products of push-forwards for two groups

Push-forwards in multiples of a twisting are additive, may be read in other coordinates and for
another group.  So the exterior product of push-forwards for two groups is a push-forward for every
group that maps to both.

## Main results

* `KTheory.CompactOperatorBundle.IsStablePush.of_comp`: other coordinates.
* `KTheory.CompactOperatorBundle.IsStablePush.along`: another group.
* `KTheory.CompactOperatorBundle.IsStablePush.prod_along`: exterior products for two groups.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

section stable

variable {G W W' Z H P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G Z H P}
  {J : EquivariantMap G W Z} {hJ : IsOpenEmbedding J.1} {z : equivariantK0 τ.action}

/-- Push-forwards in multiples are additive. -/
theorem IsStablePush.zsmul {u : ScalarK G W} (h : τ.IsStablePush hJ u z) (m : ℤ) :
    τ.IsStablePush hJ (m • u) (m • z) := by
  obtain ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, D, z', hc₀, hz, hD⟩ := h
  exact ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, D, m • z', hc₀, hz.zsmul_fst m, hD.zsmul m⟩

variable [T2Space W] [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W']

/-- **Push-forwards in multiples in other coordinates.** -/
theorem IsStablePush.of_comp {k : EquivariantMap G W' W} (hk : IsHomeomorph k.1)
    {J' : EquivariantMap G W' Z} {hJ' : IsOpenEmbedding J'.1} (h : ∀ w, J'.1 w = J.1 (k.1 w))
    {u : ScalarK G W'} (hz : τ.IsStablePush hJ' u z) :
    τ.IsStablePush hJ (scalarPush k hk.isOpenEmbedding u) z := by
  obtain ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, D, z', hc₀, hz, w, hw, hD⟩ := hz
  let e : W' ≃ₜ W := hk.homeomorph k.1
  have he : ∀ (g : G) w, e.symm (g • w) = g • e.symm w := fun g w => e.injective <| by
    rw [e.apply_symm_apply]
    exact (congrArg (g • ·) (e.apply_symm_apply w).symm).trans (k.2 g (e.symm w)).symm
  let D' : τ'.PointFrames J :=
    { Frames := D.Frames
      twisting := D.twisting
      unit := D.unit
      isSplitRepresentationClass := D.isSplitRepresentationClass
      frame := fun q => D.frame (q.1, e.symm q.2)
      isBundleMap :=
        { continuous_map := D.isBundleMap.continuous_map.comp
            (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
          proj_map := fun q => (D.isBundleMap.proj_map (q.1, e.symm q.2)).trans
            ((h _).trans (congrArg J.1 (e.apply_symm_apply q.2)))
          map_act := fun q u => D.isBundleMap.map_act (q.1, e.symm q.2) u
          map_smul := fun g q => (congrArg (fun w => D.frame (g • q.1, w)) (he g q.2)).trans
            (D.isBundleMap.map_smul g (q.1, e.symm q.2)) } }
  refine ⟨Q₀, i₁, i₂, σ₀, c₀, Q, i₃, i₄, τ', ν, D', z', hc₀, hz,
    PointFrames.IsPush.of_comp (D := D') (k := k) ⟨w, hw, Eq.trans ?_ hD⟩⟩
  exact IsBundleMap.push_congr _ _ D.isBundleMap _
    (fun q => congrArg (fun w => D.frame (q.1, w)) (e.symm_apply_apply q.2)) w

end stable

section along

variable {Γ G₁ G₂ V₁ V₂ V X₁ X₂ X H P₁ P₂ P : Type}
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
  [TopologicalSpace V₁] [MulAction G₁ V₁] [ContinuousSMul G₁ V₁]
  [TopologicalSpace V₂] [MulAction G₂ V₂] [ContinuousSMul G₂ V₂]
  [TopologicalSpace V] [T2Space V] [MulAction Γ V] [ContinuousSMul Γ V]
  [TopologicalSpace X₁] [T2Space X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [T2Space X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
  [TopologicalSpace X] [T2Space X] [MulAction Γ X] [ContinuousSMul Γ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
  [TopologicalSpace P] [MulAction Γ P] {τ₁ : CompactOperatorBundle G₁ X₁ H P₁}
  {τ₂ : CompactOperatorBundle G₂ X₂ H P₂} {τ : CompactOperatorBundle Γ X H P}
  {φ : Γ →ₜ* G₁} {ψ : Γ →ₜ* G₂} {f : EquivariantMap Γ (Along φ X₁ × Along ψ X₂) X}

/-- The restriction to another group. -/
theorem IsStablePush.along {J : EquivariantMap G₁ V₁ X₁} {hJ : IsOpenEmbedding J.1} {u z}
    (h : τ₁.IsStablePush hJ u z) {J' : EquivariantMap Γ (Along φ V₁) (Along φ X₁)}
    (hJ' : IsOpenEmbedding J'.1) (hJJ' : ∀ v, J'.1 v = J.1 v.out) :
    (τ₁.along φ).IsStablePush hJ' (scalarPull (W := Along φ V₁) (v := Along.out)
      (map_continuous φ) isProperMap_id (fun _ _ => rfl) u) (τ₁.alongK0 φ z) :=
  τ₁.pullClass_along φ z ▸ h.pull (W := Along φ V₁) (v := Along.out) (map_continuous φ)
    (τ₁.isBundleMapAlong_along φ) isProperMap_id isProperMap_id (fun _ _ => rfl) hJ' hJJ'
      fun _ ⟨v, hv⟩ => ⟨v, (hJJ' v).trans hv⟩

/-- **Products of push-forwards for two groups**, if the product of the classes of functions is
known up to a sign. -/
theorem IsStablePush.prod_along (hf : IsHomeomorph f.1) (μ : Pairing (τ₁.along φ) (τ₂.along ψ) τ f)
    {J₁ : EquivariantMap G₁ V₁ X₁} {hJ₁ : IsOpenEmbedding J₁.1} {J₂ : EquivariantMap G₂ V₂ X₂}
    {hJ₂ : IsOpenEmbedding J₂.1} {J : EquivariantMap Γ V X} (hJ : IsOpenEmbedding J.1)
    {s : EquivariantMap Γ (Along φ V₁ × Along ψ V₂) V} (hs : IsHomeomorph s.1)
    (h : ∀ v w, J.1 (s.1 (v, w)) = f.1 (Along.mk φ (J₁.1 v.out), Along.mk ψ (J₂.1 w.out)))
    {u₁ u₂ u z₁ z₂ z} (hu₁ : u₁ ∈ (trivialTwisting G₁ V₁ ℂ).twistedK)
    (hu₂ : u₂ ∈ (trivialTwisting G₂ V₂ ℂ).twistedK) {η η' : ℤˣ}
    (hu : ∀ v, (trivialPairing Γ (Along φ V₁) (Along ψ V₂)).IsProduct
      (scalarPull (v := Along.out) (map_continuous φ) isProperMap_id (fun _ _ => rfl) u₁)
      (scalarPull (v := Along.out) (map_continuous ψ) isProperMap_id (fun _ _ => rfl) u₂) v →
        scalarPush s hs.isOpenEmbedding v = (η : ℤ) • u)
    (h₁ : τ₁.IsStablePush hJ₁ u₁ ((η' : ℤ) • z₁)) (h₂ : τ₂.IsStablePush hJ₂ u₂ z₂)
    (hz : μ.IsProduct (τ₁.alongK0 φ z₁) (τ₂.alongK0 ψ z₂) z) :
    τ.IsStablePush hJ u (((η' * η : ℤˣ) : ℤ) • z) := by
  let J₁' : EquivariantMap Γ (Along φ V₁) (Along φ X₁) := ⟨J₁.1, fun g v => J₁.2 (φ g) v.out⟩
  let J₂' : EquivariantMap Γ (Along ψ V₂) (Along ψ X₂) := ⟨J₂.1, fun g v => J₂.2 (ψ g) v.out⟩
  have hv₁ := scalarPull_mem_twistedK (W := Along φ V₁) (v := Along.out) (map_continuous φ)
    isProperMap_id (fun _ _ => rfl) hu₁
  have hv₂ := scalarPull_mem_twistedK (W := Along ψ V₂) (v := Along.out) (map_continuous ψ)
    isProperMap_id (fun _ _ => rfl) hu₂
  obtain ⟨v, hv, -⟩ := (trivialPairing Γ (Along φ V₁) (Along ψ V₂)).existsUnique_isProduct
    IsHomeomorph.id hv₁ hv₂
  have hz' := hz.zsmul_fst η'
  rw [← map_zsmul] at hz'
  have h' := (IsStablePush.of_comp hs (J' := J.compMap s) (hJ := hJ)
    (hJ' := hJ.comp hs.isOpenEmbedding) (fun _ => rfl) (.prod hf μ _ h hv
      (h₁.along (φ := φ) (J' := J₁') hJ₁ fun _ => rfl)
      (h₂.along (φ := ψ) (J' := J₂') hJ₂ fun _ => rfl) hz')).zsmul η
  rw [hu v hv, smul_smul, smul_smul, Int.units_coe_mul_self, one_smul] at h'
  rwa [mul_comm]

end along

end KTheory.CompactOperatorBundle
