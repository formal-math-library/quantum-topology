/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Pullback
import Canon.Lemmas.KTheory.Sections.Surjective

/-!
# Sections over closed invariant subsets

The restriction of the sections of a twisting between closed invariant subsets of the base.  For
two closed subsets the sections over the union, the two subsets and their intersection form a
pullback square, and the sections over a directed family of closed subsets have the sections
over the intersection as limit.

## Main results

* `KTheory.CompactOperatorBundle.restrictMap`: restriction of sections.
* `KTheory.CompactOperatorBundle.isPullbackSquare_restrictMap`: the square of a closed cover.
* `KTheory.CompactOperatorBundle.isLimitCone_restrictMap`: the limit at an intersection.
-/

open Topology
open scoped ZeroAtInfty

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {S T U : SubMulAction G X}

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- The inclusion of a closed invariant subset in a larger one is a closed embedding. -/
theorem isClosedEmbedding_inclusion (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X)) :
    IsClosedEmbedding (fun x : S => (⟨x.1, h x.2⟩ : T)) :=
  ⟨IsEmbedding.inclusion h, (hS.isClosedMap_inclusion h).isClosed_range⟩

variable (τ)

/-- **The restriction of sections to a closed invariant subset.** -/
def restrictMap (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X)) :
    (τ.restrict T).Sections →ₙₐ[ℂ] (τ.restrict S).Sections :=
  (τ.isBundleMap_restrict_inclusion S h).pullback (isClosedEmbedding_inclusion h hS).isProperMap

/-- Restriction of sections is continuous. -/
theorem continuous_restrictMap (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X)) :
    Continuous (τ.restrictMap h hS) :=
  IsBundleMap.continuous_pullback _ _

/-- Restriction of sections does not increase the norm. -/
theorem norm_restrictMap_le (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X))
    (s : (τ.restrict T).Sections) : ‖τ.restrictMap h hS s‖ ≤ ‖s‖ :=
  IsBundleMap.norm_pullback_le _ _ _

/-- The values of a restriction. -/
@[simp]
theorem restrictMap_apply (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X))
    (s : (τ.restrict T).Sections) (p : τ.frames S) :
    τ.restrictMap h hS s p = s ⟨p.1, h p.2⟩ := rfl

/-- Restrictions compose. -/
@[simp]
theorem restrictMap_restrictMap (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X))
    (h' : (T : Set X) ⊆ U) (hT : IsClosed (T : Set X)) (s : (τ.restrict U).Sections) :
    τ.restrictMap h hS (τ.restrictMap h' hT s) = τ.restrictMap (h.trans h') hS s := rfl

/-- Restriction to the subset itself is the identity. -/
@[simp]
theorem restrictMap_self (hS : IsClosed (S : Set X)) (s : (τ.restrict S).Sections) :
    τ.restrictMap subset_rfl hS s = s := rfl

/-- Restriction to a closed subset is surjective. -/
theorem surjective_restrictMap [T2Space X] [LocallyCompactSpace X] (h : (S : Set X) ⊆ T)
    (hS : IsClosed (S : Set X)) (hT : IsClosed (T : Set X)) :
    Function.Surjective (τ.restrictMap h hS) := by
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  exact IsBundleMap.surjective_pullback _ (isClosedEmbedding_inclusion h hS)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Restriction commutes with the actions. -/
theorem isEquivariant_restrictMap (h : (S : Set X) ⊆ T) (hS : IsClosed (S : Set X)) :
    (τ.restrict T).sectionsAction.IsEquivariant (τ.restrict S).sectionsAction
      (τ.restrictMap h hS) :=
  IsBundleMap.isEquivariant_pullback _ _

section Cover

variable {S₀ S₁ S₂ : SubMulAction G X}

/-- **Two closed invariant subsets give a pullback square of sections.** -/
theorem isPullbackSquare_restrictMap [T2Space X] [LocallyCompactSpace X]
    (h₁ : (S₁ : Set X) ⊆ S) (h₂ : (S₂ : Set X) ⊆ S) (h₁₀ : (S₀ : Set X) ⊆ S₁)
    (h₂₀ : (S₀ : Set X) ⊆ S₂) (hcov : (S : Set X) ⊆ S₁ ∪ S₂)
    (hinter : (S₁ : Set X) ∩ S₂ ⊆ S₀) (hc₀ : IsClosed (S₀ : Set X))
    (hc₁ : IsClosed (S₁ : Set X)) (hc₂ : IsClosed (S₂ : Set X)) :
    AlgAction.IsPullbackSquare (τ.restrict S).sectionsAction (τ.restrict S₁).sectionsAction
      (τ.restrict S₂).sectionsAction (τ.restrict S₀).sectionsAction (τ.restrictMap h₁ hc₁)
      (τ.restrictMap h₂ hc₂) (τ.restrictMap h₁₀ hc₀) (τ.restrictMap h₂₀ hc₀) where
  equivariant_fst := τ.isEquivariant_restrictMap _ _
  equivariant_snd := τ.isEquivariant_restrictMap _ _
  equivariant_left := τ.isEquivariant_restrictMap _ _
  equivariant_right := τ.isEquivariant_restrictMap _ _
  continuous_fst := τ.continuous_restrictMap _ _
  continuous_snd := τ.continuous_restrictMap _ _
  continuous_left := τ.continuous_restrictMap _ _
  continuous_right := τ.continuous_restrictMap _ _
  comm _ := rfl
  ext s t e₁ e₂ := Sections.ext fun p => by
    rcases hcov p.2 with hp | hp
    · exact congrArg (fun f : (τ.restrict S₁).Sections => f ⟨p.1, hp⟩) e₁
    · exact congrArg (fun f : (τ.restrict S₂).Sections => f ⟨p.1, hp⟩) e₂
  exists_eq s₁ s₂ he := by
    classical
    let f : τ.frames S → H →L[ℂ] H := fun p =>
      if hp : τ.proj p.1 ∈ (S₁ : Set X) then s₁ ⟨p.1, hp⟩
      else s₂ ⟨p.1, (hcov p.2).resolve_left hp⟩
    have hf₁ : ∀ (p : τ.frames S) (hp : τ.proj p.1 ∈ (S₁ : Set X)), f p = s₁ ⟨p.1, hp⟩ :=
      fun p hp => dif_pos hp
    have hf₂ : ∀ (p : τ.frames S) (hp : τ.proj p.1 ∈ (S₂ : Set X)), f p = s₂ ⟨p.1, hp⟩ :=
      fun p hp => by
      by_cases hp₁ : τ.proj p.1 ∈ (S₁ : Set X)
      · rw [hf₁ p hp₁]
        exact congrArg (fun g : (τ.restrict S₀).Sections => g ⟨p.1, hinter ⟨hp₁, hp⟩⟩) he
      · exact dif_neg hp₁
    have hcp : Continuous fun p : τ.frames S => τ.proj p.1 :=
      τ.continuous_proj.comp continuous_subtype_val
    have hcont : Continuous f := by
      rw [← continuousOn_univ, show (Set.univ : Set (τ.frames S)) =
        (fun p : τ.frames S => τ.proj p.1) ⁻¹' S₁ ∪ (fun p : τ.frames S => τ.proj p.1) ⁻¹' S₂
        from (Set.eq_univ_of_forall fun p : τ.frames S => hcov p.2).symm]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (hc₁.preimage hcp) (hc₂.preimage hcp)
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (s₁.isSection.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun q : (fun p : τ.frames S => τ.proj p.1) ⁻¹' (S₁ : Set X) => q.2)).congr
          fun q => (hf₁ q.1 q.2).symm
      · rw [continuousOn_iff_continuous_domRestrict]
        exact (s₂.isSection.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          fun q : (fun p : τ.frames S => τ.proj p.1) ⁻¹' (S₂ : Set X) => q.2)).congr
          fun q => (hf₂ q.1 q.2).symm
    have hsec : (τ.restrict S).IsSection f := by
      refine ⟨hcont, fun p => ?_, fun p u => ?_, fun ε hε => ?_⟩
      · rcases hcov p.2 with hp | hp
        · rw [hf₁ p hp]; exact s₁.isSection.2.1 _
        · rw [hf₂ p hp]; exact s₂.isSection.2.1 _
      · rcases hcov p.2 with hp | hp
        · have hp' : τ.proj ((τ.restrict S).act p u).1 ∈ (S₁ : Set X) := by
            show τ.proj (τ.act p.1 u) ∈ _
            rwa [τ.proj_act]
          rw [hf₁ p hp, hf₁ _ hp']
          exact s₁.isSection.2.2.1 ⟨p.1, hp⟩ u
        · have hp' : τ.proj ((τ.restrict S).act p u).1 ∈ (S₂ : Set X) := by
            show τ.proj (τ.act p.1 u) ∈ _
            rwa [τ.proj_act]
          rw [hf₂ p hp, hf₂ _ hp']
          exact s₂.isSection.2.2.1 ⟨p.1, hp⟩ u
      · obtain ⟨K₁, hK₁, h₁'⟩ := s₁.isSection.2.2.2 ε hε
        obtain ⟨K₂, hK₂, h₂'⟩ := s₂.isSection.2.2.2 ε hε
        refine ⟨(fun x : S₁ => (⟨x.1, h₁ x.2⟩ : S)) '' K₁ ∪
            (fun x : S₂ => (⟨x.1, h₂ x.2⟩ : S)) '' K₂,
          (hK₁.image (isClosedEmbedding_inclusion h₁ hc₁).continuous).union
            (hK₂.image (isClosedEmbedding_inclusion h₂ hc₂).continuous), fun p hp => ?_⟩
        rcases hcov p.2 with hm | hm
        · rw [hf₁ p hm]
          exact h₁' _ fun hK => hp (Or.inl ⟨_, hK, rfl⟩)
        · rw [hf₂ p hm]
          exact h₂' _ fun hK => hp (Or.inr ⟨_, hK, rfl⟩)
    exact ⟨Sections.mk f hsec, Sections.ext fun p => hf₁ ⟨p.1, h₁ p.2⟩ p.2,
      Sections.ext fun p => hf₂ ⟨p.1, h₂ p.2⟩ p.2⟩
  surjective_left := τ.surjective_restrictMap _ _ hc₁
  surjective_right := τ.surjective_restrictMap _ _ hc₂

end Cover

section Limit

variable {ι : Type*} [Preorder ι] [Nonempty ι] (Si : ι → SubMulAction G X) (hanti : ∀ {i j}, i ≤ j →
    (Si j : Set X) ⊆ Si i) (hdir : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
  (hc : ∀ i, IsClosed (Si i : Set X)) (hS : IsClosed (S : Set X))
  (hsub : ∀ i, (S : Set X) ⊆ Si i) (hmeet : ⋂ i, (Si i : Set X) ⊆ S)

include hdir hmeet in
/-- **The sections over a directed family of closed subsets have the sections over their
intersection as limit.** -/
theorem isLimitCone_restrictMap [T2Space X] [LocallyCompactSpace X] :
    AlgAction.IsLimitCone (fun i => (τ.restrict (Si i)).Sections) (τ.restrict S).sectionsAction
      (fun i => (τ.restrict (Si i)).sectionsAction)
      (fun {_ j} h => τ.restrictMap (hanti h) (hc j))
      (fun i => τ.restrictMap (hsub i) hS) where
  directed := hdir
  equivariant_map h := τ.isEquivariant_restrictMap _ _
  equivariant_cone i := τ.isEquivariant_restrictMap _ _
  continuous_cone i := τ.continuous_restrictMap _ _
  map_map _ _ _ := rfl
  cone_map _ _ := rfl
  norm_map_le h s := τ.norm_restrictMap_le _ _ s
  dense a ε hε := by
    obtain ⟨b, hb⟩ := τ.surjective_restrictMap (hsub (Classical.arbitrary ι)) hS (hc _) a
    exact ⟨_, b, by rw [hb, sub_self, norm_zero]; exact hε⟩
  exists_norm_map_lt i s ε hε := by
    obtain ⟨r, hr, hrε⟩ := exists_between hε
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    obtain ⟨N, hN, hNp⟩ :=
      exists_continuous_norm_eq (τ := τ.restrict (Si i)) s.isSection.1 s.isSection.2.2.1
    obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 r hr0
    -- the set where the section is large, and its traces on the family
    let L : Set (Si i) := K ∩ N ⁻¹' Set.Ici r
    have hL : IsCompact L := hK.inter_right (isClosed_Ici.preimage hN)
    let κ := {j : ι // i ≤ j}
    have : Nonempty κ := ⟨⟨i, le_rfl⟩⟩
    obtain ⟨⟨j, hij⟩, hj⟩ := hL.elim_directed_family_closed
      (fun j : κ => ((↑) : Si i → X) ⁻¹' (Si j.1 : Set X))
      (fun j => (hc j.1).preimage continuous_subtype_val)
      (by
        refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hxL, hx⟩ => ?_
        have hxS : (x : X) ∈ (S : Set X) := hmeet (Set.mem_iInter.2 fun k => by
          obtain ⟨m, hm, hm'⟩ := hdir i k
          exact hanti hm' (Set.mem_iInter.1 hx ⟨m, hm⟩))
        obtain ⟨p, hp⟩ := (τ.restrict S).surjective_proj ⟨x.1, hxS⟩
        have hpx : (τ.restrict (Si i)).proj ⟨p.1, hsub i p.2⟩ = x :=
          Subtype.ext (congrArg (fun y : S => (y : X)) hp)
        have hle : N x ≤ ‖τ.restrictMap (hsub i) hS s‖ := by
          rw [← hpx, hNp]
          exact (τ.restrictMap (hsub i) hS s).norm_apply_le p
        exact absurd hxL.2 (not_le.2 (hle.trans_lt hr)))
      (fun a b => by
        obtain ⟨m, ha, hb⟩ := hdir a.1 b.1
        exact ⟨⟨m, a.2.trans ha⟩, Set.preimage_mono (hanti ha), Set.preimage_mono (hanti hb)⟩)
    refine ⟨j, hij, lt_of_le_of_lt ((Sections.norm_le hr0.le).2 fun p => ?_) hrε⟩
    rw [restrictMap_apply]
    by_contra hlt
    rw [not_le] at hlt
    let p' : τ.frames (Si i) := ⟨p.1, hanti hij p.2⟩
    refine Set.eq_empty_iff_forall_notMem.1 hj ((τ.restrict (Si i)).proj p') ⟨⟨?_, ?_⟩, p.2⟩
    · by_contra hK'
      exact lt_irrefl r (hlt.trans (hout p' hK'))
    · show r ≤ N _
      rw [hNp]
      exact hlt.le

end Limit

end KTheory.CompactOperatorBundle
