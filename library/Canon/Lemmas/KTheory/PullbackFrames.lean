/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.Sections.Maps

/-!
# Pull-backs of twistings and maps over the base

A map of twistings over an equivariant map `f` of the spaces is the same thing as an isomorphism
with the pull-back along `f`.  This determines the pull-back up to isomorphism.

## Main results

* `KTheory.CompactOperatorBundle.isBundleMap_iff_exists_homeomorph_pullback`: maps of twistings over
  `f` are isomorphisms with the pull-back along `f`.
-/

namespace KTheory.CompactOperatorBundle

variable {G X Y H P Q : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G Y X}
  {σ : CompactOperatorBundle G Y H Q} {F : Q → P}

/-- **The pull-back of a twisting is what maps over the base factor through.**  A map `F` of the
frames of a twisting `σ` over `Y` to the frames of `τ` is a map of twistings over `f` if and only if
it is an isomorphism of `σ` with the pull-back of `τ` along `f`, followed by the projection. -/
theorem isBundleMap_iff_exists_homeomorph_pullback :
    IsBundleMap σ τ f.1 F ↔ ∃ e : Q ≃ₜ τ.PullbackFrames f,
      IsBundleMap σ (τ.pullback f) id e ∧ ∀ q, (e q).1.2 = F q := by
  constructor
  · intro hF
    have hL : IsBundleMap σ (τ.pullback f) id
        fun q => ⟨(σ.proj q, F q), (hF.proj_map q).symm⟩ :=
      { continuous_map := (σ.continuous_proj.prodMk hF.continuous_map).subtype_mk _
        proj_map := fun _ => rfl
        map_act := fun q u => Subtype.ext (Prod.ext (σ.proj_act q u) (hF.map_act q u))
        map_smul := fun g q => Subtype.ext (Prod.ext (σ.proj_smul g q) (hF.map_smul g q)) }
    exact ⟨(hL.isOpenEmbedding .id).isEmbedding.toHomeomorphOfSurjective fun _ =>
      hL.range_eq.ge ⟨_, rfl⟩, hL, fun _ => rfl⟩
  · rintro ⟨e, he, h⟩
    obtain rfl : (fun q => (e q).1.2) = F := funext h
    exact
      { continuous_map := continuous_snd.comp (continuous_subtype_val.comp e.continuous)
        proj_map := fun q => (e q).2.symm.trans (congrArg f.1 (he.proj_map q))
        map_act := fun q u => congrArg (fun r => r.1.2) (he.map_act q u)
        map_smul := fun g q => congrArg (fun r => r.1.2) (he.map_smul g q) }

end KTheory.CompactOperatorBundle
