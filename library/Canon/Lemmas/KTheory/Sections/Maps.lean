/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback.BundleMap
import Canon.Lemmas.KTheory.Sections.Norm
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Maps of twistings and their maps of sections

A map of twistings over a map `f` of the bases is a map of the bundles of frames that commutes
with the two actions and lies over `f`.  Over a proper map it pulls sections back, and over an
open embedding it is an open embedding, along which sections are extended by zero.  The pieces
of a twisting over invariant subsets of the base are twistings.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.pullback`: the map of sections over a proper map.
* `KTheory.CompactOperatorBundle.IsBundleMap.isOpenEmbedding`: over an open embedding a map of
  twistings is an open embedding.
* `KTheory.CompactOperatorBundle.IsBundleMap.extend`: the extension of sections by zero.
* `KTheory.CompactOperatorBundle.IsBundleMap.exists_extend_eq`: a section that vanishes off
  the open set is an extension by zero.
* `KTheory.CompactOperatorBundle.restrict`: the twisting over an invariant subset.
-/

open Topology

noncomputable section

namespace KTheory

namespace Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse of a frame, as an automorphism of the algebra of operators. -/
def inverse (ψ : Frame H) : (H →L[ℂ] H) → (H →L[ℂ] H) :=
  Function.surjInv ψ.surjective

/-- A frame takes the value of its inverse back. -/
theorem apply_inverse (ψ : Frame H) (T : H →L[ℂ] H) : ψ.1 (ψ.inverse T) = T :=
  Function.surjInv_eq ψ.surjective T

/-- A frame is injective. -/
theorem injective (ψ : Frame H) : Function.Injective ψ.1 := fun T T' h => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← ψ.norm_apply, ψ.map_sub, h, sub_self, norm_zero]

/-- The inverse of a frame takes compact operators to compact operators. -/
theorem isCompactOperator_inverse (ψ : Frame H) {T : H →L[ℂ] H} (hT : IsCompactOperator T) :
    IsCompactOperator (ψ.inverse T) := by
  obtain ⟨w, hw⟩ := ψ.2
  have h : star (w : H →L[ℂ] H) * w = 1 := Unitary.star_mul_self_of_mem w.2
  have he : ψ.inverse T = (w : H →L[ℂ] H) * T * star (w : H →L[ℂ] H) := by
    refine ψ.injective ((ψ.apply_inverse T).trans ?_)
    rw [hw]
    calc T = star (w : H →L[ℂ] H) * w * T * (star (w : H →L[ℂ] H) * w) := by
          rw [h, one_mul, mul_one]
      _ = star (w : H →L[ℂ] H) * ((w : H →L[ℂ] H) * T * star (w : H →L[ℂ] H)) * w := by
          simp only [mul_assoc]
  rw [he]
  exact (hT.clm_comp (w : H →L[ℂ] H)).comp_clm (star (w : H →L[ℂ] H))

/-- The inverse of a frame at a compact operator depends continuously on the frame, as frames
are isometries. -/
theorem continuous_inverse {Y : Type*} [TopologicalSpace Y] {φ : Y → Frame H} (hφ : Continuous φ)
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) : Continuous fun y => (φ y).inverse K := by
  refine continuous_iff_continuousAt.2 fun y => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have he : ∀ y', ‖(φ y').inverse K - (φ y).inverse K‖ =
      ‖K - (φ y').1 ((φ y).inverse K)‖ := fun y' => by
    rw [← (φ y').norm_apply, map_sub, apply_inverse]
  simp only [he]
  have hc := ((continuous_const (y := K)).sub
    ((continuous_apply ((φ y).isCompactOperator_inverse hK)).comp hφ)).norm
  exact hc.tendsto' y 0 (by simp [apply_inverse])

end Frame

namespace CompactOperatorBundle

variable {G X X' H P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']

variable {τ' : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P}
  {f : X' → X} {F : P' → P}

namespace IsBundleMap

variable (hb : IsBundleMap τ' τ f F)

include hb

/-- The pullback of a section along a proper map is a section. -/
theorem isSection_comp (hf : IsProperMap f) {s : P → H →L[ℂ] H} (hs : τ.IsSection s) :
    τ'.IsSection (s ∘ F) := by
  refine ⟨hs.1.comp hb.continuous_map, fun p => hs.2.1 _, fun p u => ?_, fun ε hε => ?_⟩
  · simp only [Function.comp_apply, hb.map_act, hs.2.2.1]
  · obtain ⟨K, hK, hout⟩ := hs.2.2.2 ε hε
    exact ⟨f ⁻¹' K, hf.isCompact_preimage hK, fun p hp => hout _ fun h => hp (by
      show f _ ∈ K
      rwa [← hb.proj_map])⟩

/-- Over an injective map of the bases a map of twistings is injective. -/
theorem injective (hf : Function.Injective f) : Function.Injective F := by
  intro p q h
  have hpq : τ'.proj p = τ'.proj q := hf (by rw [← hb.proj_map, ← hb.proj_map, h])
  obtain ⟨u, rfl⟩ := τ'.exists_act_eq p q hpq
  rw [hb.map_act] at h
  exact ((τ'.act_eq_self_iff p u).2 ((τ.act_eq_self_iff (F p) u).1 h.symm)).symm

/-- The frames over the image of the bases are the image of the frames. -/
theorem range_eq : Set.range F = τ.proj ⁻¹' Set.range f := by
  refine Set.Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨τ'.proj p, (hb.proj_map p).symm⟩
  · obtain ⟨x, hx⟩ := hq
    obtain ⟨p, rfl⟩ := τ'.surjective_proj x
    obtain ⟨u, hu⟩ := τ.exists_act_eq (F p) q ((hb.proj_map p).trans hx)
    exact ⟨τ'.act p u, (hb.map_act p u).trans hu⟩

/-- **Over an open embedding of the bases a map of twistings is an open embedding.** -/
theorem isOpenEmbedding (hf : IsOpenEmbedding f) : IsOpenEmbedding F := by
  classical
  refine .of_continuous_injective_isOpenMap hb.continuous_map (hb.injective hf.injective)
    fun W hW => isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨U, hU, hxU, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj (F p))
  obtain ⟨U', hU', hxU', φ', hφ'₁, hφ'₂⟩ := τ'.exists_trivialization (τ'.proj p)
  let V : Set X' := U' ∩ f ⁻¹' U
  have hV : IsOpen V := hU'.inter (hU.preimage hf.continuous)
  let O : Set P := τ.proj ⁻¹' (f '' V)
  have hO : IsOpen O := (hf.isOpenMap V hV).preimage τ.continuous_proj
  -- the point of `V` below a frame over the image
  let e : V ≃ₜ f '' V :=
    (hf.toIsEmbedding.comp .subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe]))
  have he : ∀ v : V, ((e v : f '' V) : X) = f v.1 := fun v => rfl
  let pt : O → V := fun q => e.symm ⟨τ.proj q.1, q.2⟩
  have hpt : Continuous pt :=
    e.symm.continuous.comp ((τ.continuous_proj.comp continuous_subtype_val).subtype_mk _)
  have hfpt : ∀ q : O, f (pt q).1 = τ.proj q.1 := fun q => by
    rw [← he, e.apply_symm_apply]
  -- the frame of the image of the identity frame
  let p₀ : V → τ'.proj ⁻¹' U' := fun v => φ'.symm (⟨v.1, v.2.1⟩, Frame.one)
  have hp₀ : ∀ v, τ'.proj (p₀ v).1 = v.1 := fun v => by
    rw [← hφ'₁, φ'.apply_symm_apply]
  have hFp₀ : ∀ v, F (p₀ v).1 ∈ τ.proj ⁻¹' U := fun v => by
    rw [Set.mem_preimage, hb.proj_map, hp₀]
    exact v.2.2
  let a : V → Frame H := fun v => (φ ⟨F (p₀ v).1, hFp₀ v⟩).2
  have ha : Continuous a :=
    continuous_snd.comp (φ.continuous.comp ((hb.continuous_map.comp (continuous_subtype_val.comp
      (φ'.symm.continuous.comp ((continuous_subtype_val.subtype_mk _).prodMk
        continuous_const)))).subtype_mk _))
  have hqU : ∀ q : O, q.1 ∈ τ.proj ⁻¹' U := fun q => by
    obtain ⟨v, hv, hvq⟩ := q.2
    show τ.proj q.1 ∈ U
    rw [← hvq]
    exact hv.2
  let χ : O → Frame H := fun q => (φ ⟨q.1, hqU q⟩).2
  have hχ : Continuous χ :=
    continuous_snd.comp (φ.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hu : ∀ q : O, ∃ u, (a (pt q)).act u = χ q := fun q => Frame.exists_act_eq _ _
  choose u hu using hu
  let ψ : O → Frame H := fun q => Frame.one.act (u q)
  have hψ : Continuous ψ := by
    refine Frame.continuous_iff_apply.2 fun K hK => ?_
    have hval : ∀ q, (ψ q).1 K = (χ q).1 ((a (pt q)).inverse K) := fun q => by
      rw [← hu q]
      show (Frame.one.act (u q)).1 K = _
      rw [Frame.act_apply, Frame.act_apply, Frame.apply_inverse, Frame.one_apply]
    simp only [hval]
    exact Frame.continuous_apply_comp hχ (Frame.continuous_inverse (ha.comp hpt) hK)
      fun q => (a (pt q)).isCompactOperator_inverse hK
  let inv : O → P' := fun q => (φ'.symm (⟨(pt q).1, (pt q).2.1⟩, ψ q)).1
  have hinv : Continuous inv := continuous_subtype_val.comp (φ'.symm.continuous.comp
    (((continuous_subtype_val.comp hpt).subtype_mk _).prodMk hψ))
  have hFinv : ∀ q : O, F (inv q) = q.1 := by
    intro q
    have hm : τ'.act (p₀ (pt q)).1 (u q) ∈ τ'.proj ⁻¹' U' := by
      rw [Set.mem_preimage, τ'.proj_act]
      exact (p₀ (pt q)).2
    have h1 : inv q = τ'.act (p₀ (pt q)).1 (u q) := by
      refine congrArg Subtype.val (φ'.injective (a₂ := ⟨_, hm⟩) (Prod.ext (Subtype.ext ?_) ?_))
      · rw [φ'.apply_symm_apply, hφ'₁, τ'.proj_act, hp₀]
      · rw [φ'.apply_symm_apply, hφ'₂ (p₀ (pt q)) (u q) hm, φ'.apply_symm_apply]
    have hm' : τ.act (F (p₀ (pt q)).1) (u q) ∈ τ.proj ⁻¹' U := by
      rw [Set.mem_preimage, τ.proj_act]
      exact hFp₀ _
    rw [h1, hb.map_act]
    refine congrArg Subtype.val (φ.injective (a₁ := ⟨_, hm'⟩) (a₂ := ⟨q.1, hqU q⟩)
      (Prod.ext (Subtype.ext ?_) ?_))
    · rw [hφ₁, hφ₁, τ.proj_act, hb.proj_map, hp₀, hfpt]
    · rw [hφ₂ ⟨_, hFp₀ _⟩ (u q) hm']
      exact hu q
  refine ⟨Subtype.val '' (inv ⁻¹' W), ?_, hO.isOpenMap_subtype_val _ (hW.preimage hinv), ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨inv q, hq, hFinv q⟩
  · have hfU : f (τ'.proj p) ∈ U := by rw [← hb.proj_map]; exact hxU
    have hmem : F p ∈ O := ⟨τ'.proj p, ⟨hxU', hfU⟩, (hb.proj_map p).symm⟩
    refine ⟨⟨F p, hmem⟩, ?_, rfl⟩
    rwa [Set.mem_preimage, hb.injective hf.injective (hFinv ⟨F p, hmem⟩)]

open Classical in
/-- The extension by zero of a section over an open embedding is a section. -/
theorem isSection_extend [T2Space X] (hf : IsOpenEmbedding f) {s : P' → H →L[ℂ] H}
    (hs : τ'.IsSection s) : τ.IsSection (Function.extend F s 0) := by
  have hF := hb.isOpenEmbedding hf
  have hout : ∀ q, τ.proj q ∉ Set.range f → Function.extend F s 0 q = 0 := fun q hq =>
    Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hq ⟨τ'.proj p, by rw [← hb.proj_map, hp]⟩
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ K : Set X', IsCompact K ∧
      ∀ q, τ.proj q ∉ f '' K → ‖Function.extend F s 0 q‖ < ε := by
    intro ε hε
    obtain ⟨K, hK, hKout⟩ := hs.2.2.2 ε hε
    refine ⟨K, hK, fun q hq => ?_⟩
    by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      rw [hF.injective.extend_apply]
      exact hKout p fun hp => hq ⟨_, hp, (hb.proj_map p).symm⟩
    · rwa [Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero]
  refine ⟨continuous_iff_continuousAt.2 fun q => ?_, fun q => ?_, fun q u => ?_, fun ε hε => ?_⟩
  · by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      rw [← hF.continuousAt_iff, Function.extend_comp hF.injective]
      exact hs.1.continuousAt
    · rw [ContinuousAt, Function.extend_apply' _ _ _ h, Pi.zero_apply]
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      obtain ⟨K, hK, hKout⟩ := hsmall ε hε
      have hq : τ.proj q ∉ f '' K := fun hq => h (show q ∈ Set.range F from hb.range_eq ▸
        Set.image_subset_range f K hq)
      filter_upwards [((hK.image hf.continuous).isClosed.isOpen_compl.preimage
        τ.continuous_proj).mem_nhds hq] with q' hq'
      rw [dist_zero_right]
      exact hKout q' hq'
  · by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      rw [hF.injective.extend_apply]
      exact hs.2.1 p
    · rw [Function.extend_apply' _ _ _ h]
      exact isCompactOperator_zero
  · by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      rw [← hb.map_act, hF.injective.extend_apply, hF.injective.extend_apply, hs.2.2.1]
    · have hq : τ.proj q ∉ Set.range f := fun hq => h (show q ∈ Set.range F from hb.range_eq ▸ hq)
      rw [hout _ (by rwa [τ.proj_act]), hout _ hq, mul_zero, zero_mul]
  · obtain ⟨K, hK, hKout⟩ := hsmall ε hε
    exact ⟨f '' K, hK.image hf.continuous, hKout⟩

/-- The pullback of sections along a proper map, as a map of algebras. -/
def pullback (hf : IsProperMap f) : τ.Sections →ₙₐ[ℂ] τ'.Sections where
  toFun s := Sections.mk (s ∘ F) (hb.isSection_comp hf s.isSection)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The values of a pullback. -/
@[simp]
theorem pullback_apply (hf : IsProperMap f) (s : τ.Sections) (p : P') :
    hb.pullback hf s p = s (F p) := rfl

/-- Pullback does not increase the norm. -/
theorem norm_pullback_le (hf : IsProperMap f) (s : τ.Sections) : ‖hb.pullback hf s‖ ≤ ‖s‖ :=
  (Sections.norm_le (norm_nonneg s)).2 fun _ => s.norm_apply_le _

/-- Pullback is continuous. -/
theorem continuous_pullback (hf : IsProperMap f) : Continuous (hb.pullback hf) :=
  AddMonoidHomClass.continuous_of_bound (hb.pullback hf) 1 fun s => by
    rw [one_mul]
    exact hb.norm_pullback_le hf s

/-- Extension by zero along an open embedding, as a map of algebras. -/
def extend [T2Space X] (hf : IsOpenEmbedding f) : τ'.Sections →ₙₐ[ℂ] τ.Sections where
  toFun s := Sections.mk (Function.extend F s 0) (hb.isSection_extend hf s.isSection)
  map_smul' c s := Sections.ext fun q => by
    by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      simp [(hb.isOpenEmbedding hf).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_zero' := Sections.ext fun q => by
    by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      simp [(hb.isOpenEmbedding hf).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_add' s t := Sections.ext fun q => by
    by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      simp [(hb.isOpenEmbedding hf).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_mul' s t := Sections.ext fun q => by
    by_cases h : ∃ p, F p = q
    · obtain ⟨p, rfl⟩ := h
      simp [(hb.isOpenEmbedding hf).injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

/-- The values of an extension over the open set. -/
@[simp]
theorem extend_apply_map [T2Space X] (hf : IsOpenEmbedding f) (s : τ'.Sections) (p : P') :
    hb.extend hf s (F p) = s p :=
  (hb.isOpenEmbedding hf).injective.extend_apply _ _ p

/-- An extension vanishes off the open set. -/
theorem extend_apply_of_not_mem [T2Space X] (hf : IsOpenEmbedding f) (s : τ'.Sections) {q : P}
    (hq : τ.proj q ∉ Set.range f) : hb.extend hf s q = 0 :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hq ⟨τ'.proj p, by rw [← hb.proj_map, hp]⟩

/-- Extension by zero is an isometry. -/
theorem norm_extend [T2Space X] (hf : IsOpenEmbedding f) (s : τ'.Sections) :
    ‖hb.extend hf s‖ = ‖s‖ := by
  refine le_antisymm ((Sections.norm_le (norm_nonneg s)).2 fun q => ?_)
    ((Sections.norm_le (norm_nonneg _)).2 fun p => ?_)
  · by_cases h : τ.proj q ∈ Set.range f
    · obtain ⟨p, rfl⟩ : q ∈ Set.range F := hb.range_eq ▸ h
      rw [hb.extend_apply_map]
      exact s.norm_apply_le p
    · rw [hb.extend_apply_of_not_mem hf s h, norm_zero]
      exact norm_nonneg s
  · rw [← hb.extend_apply_map hf s p]
    exact Sections.norm_apply_le _ _

/-- Extension by zero is injective. -/
theorem extend_injective [T2Space X] (hf : IsOpenEmbedding f) :
    Function.Injective (hb.extend hf) := fun s t h => Sections.ext fun p => by
  rw [← hb.extend_apply_map hf s, h, hb.extend_apply_map]

/-- **A section that vanishes off the open set is an extension by zero.** -/
theorem exists_extend_eq [T2Space X] (hf : IsOpenEmbedding f) (s : τ.Sections)
    (h0 : ∀ q, τ.proj q ∉ Set.range f → s q = 0) : ∃ t, hb.extend hf t = s := by
  have ht : τ'.IsSection fun p => s (F p) := by
    refine ⟨s.isSection.1.comp hb.continuous_map, fun p => s.isSection.2.1 _, fun p u => ?_,
      fun ε hε => ?_⟩
    · show s (F (τ'.act p u)) = _
      rw [hb.map_act, s.isSection.2.2.1]
    · obtain ⟨N, hN, hNp⟩ := exists_continuous_norm_eq s.isSection.1 s.isSection.2.2.1
      obtain ⟨K, hK, hout⟩ := s.isSection.2.2.2 ε hε
      have hsub : K ∩ N ⁻¹' Set.Ici ε ⊆ Set.range f := fun x hx => by
        obtain ⟨q, rfl⟩ := τ.surjective_proj x
        by_contra h
        have h1 : ε ≤ N (τ.proj q) := hx.2
        rw [hNp, h0 q h, norm_zero] at h1
        exact absurd h1 (not_le.2 hε)
      refine ⟨f ⁻¹' (K ∩ N ⁻¹' Set.Ici ε), hf.isInducing.isCompact_iff.2 ?_, fun p hp => ?_⟩
      · rw [Set.image_preimage_eq_of_subset hsub]
        exact hK.inter_right (isClosed_Ici.preimage hN)
      · by_cases hpK : τ.proj (F p) ∈ K
        · have : ¬ ε ≤ N (τ.proj (F p)) := fun h => hp (by
            show f (τ'.proj p) ∈ K ∩ N ⁻¹' Set.Ici ε
            rw [← hb.proj_map]
            exact ⟨hpK, h⟩)
          rwa [hNp, not_le] at this
        · exact hout _ hpK
  refine ⟨Sections.mk _ ht, Sections.ext fun q => ?_⟩
  by_cases h : τ.proj q ∈ Set.range f
  · obtain ⟨p, rfl⟩ : q ∈ Set.range F := hb.range_eq ▸ h
    rw [hb.extend_apply_map, Sections.mk_apply]
  · rw [hb.extend_apply_of_not_mem hf _ h, h0 q h]

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Pullback commutes with the actions. -/
theorem isEquivariant_pullback (hf : IsProperMap f) :
    τ.sectionsAction.IsEquivariant τ'.sectionsAction (hb.pullback hf) := fun g s =>
  Sections.ext fun p => by simp [sectionsAction, hb.map_smul]

/-- Extension by zero commutes with the actions. -/
theorem isEquivariant_extend [T2Space X] (hf : IsOpenEmbedding f) :
    τ'.sectionsAction.IsEquivariant τ.sectionsAction (hb.extend hf) := fun g s =>
  Sections.ext fun q => by
    simp only [sectionsAction, sectionsTranslate_apply]
    by_cases h : τ.proj q ∈ Set.range f
    · obtain ⟨p, rfl⟩ : q ∈ Set.range F := hb.range_eq ▸ h
      rw [hb.extend_apply_map, ← hb.map_smul, hb.extend_apply_map, sectionsTranslate_apply]
    · have hg : τ.proj (g⁻¹ • q) ∉ Set.range f := fun hg => by
        obtain ⟨p, hp⟩ : g⁻¹ • q ∈ Set.range F := hb.range_eq ▸ hg
        exact h ⟨τ'.proj (g • p), by rw [← hb.proj_map, hb.map_smul, hp, smul_inv_smul]⟩
      rw [hb.extend_apply_of_not_mem hf _ h, hb.extend_apply_of_not_mem hf _ hg]

end IsBundleMap

/-- The composite of maps of twistings is a map of twistings. -/
theorem IsBundleMap.comp {X'' P'' : Type*} [TopologicalSpace X''] [MulAction G X'']
    [ContinuousSMul G X''] [TopologicalSpace P''] [MulAction G P'']
    {τ'' : CompactOperatorBundle G X'' H P''} {f' : X'' → X'} {F' : P'' → P'}
    (hb : IsBundleMap τ' τ f F) (hb' : IsBundleMap τ'' τ' f' F') :
    IsBundleMap τ'' τ (f ∘ f') (F ∘ F') where
  continuous_map := hb.continuous_map.comp hb'.continuous_map
  proj_map p := by simp [hb.proj_map, hb'.proj_map]
  map_act p u := by simp [hb.map_act, hb'.map_act]
  map_smul g p := by simp [hb.map_smul, hb'.map_smul]

section Restrict

variable (τ) (S : SubMulAction G X)

/-- The frames over an invariant subset of the base. -/
def frames : SubMulAction G P where
  carrier := τ.proj ⁻¹' (S : Set X)
  smul_mem' g p hp := by
    rw [Set.mem_preimage, τ.proj_smul]
    exact S.smul_mem g hp

/-- **The twisting over an invariant subset of the base.** -/
def restrict : CompactOperatorBundle G S H (τ.frames S) where
  proj p := ⟨τ.proj p.1, p.2⟩
  continuous_proj := (τ.continuous_proj.comp continuous_subtype_val).subtype_mk _
  act p u := ⟨τ.act p.1 u, show τ.proj (τ.act p.1 u) ∈ (S : Set X) by
    rw [τ.proj_act]; exact p.2⟩
  act_one p := Subtype.ext (τ.act_one p.1)
  act_mul p u v := Subtype.ext (τ.act_mul p.1 u v)
  proj_act p u := Subtype.ext (τ.proj_act p.1 u)
  exists_trivialization x := by
    obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization x.1
    have hmem : ∀ z : (Subtype.val ⁻¹' U : Set S) × Frame H,
        (φ.symm (⟨z.1.1.1, z.1.2⟩, z.2)).1 ∈ τ.frames S := fun z => by
      show τ.proj _ ∈ (S : Set X)
      rw [← hφ₁, φ.apply_symm_apply]
      exact z.1.1.2
    let W : Set S := Subtype.val ⁻¹' U
    let pr : τ.frames S → S := fun p => ⟨τ.proj p.1, p.2⟩
    have hpr : Continuous pr := (τ.continuous_proj.comp continuous_subtype_val).subtype_mk _
    have hinvU : ∀ z : W × Frame H, (⟨_, hmem z⟩ : τ.frames S) ∈ pr ⁻¹' W := fun z => by
      show τ.proj _ ∈ U
      rw [← hφ₁, φ.apply_symm_apply]
      exact z.1.2
    let e : pr ⁻¹' W ≃ₜ W × Frame H :=
      { toFun := fun p => (⟨pr p.1, p.2⟩, (φ ⟨p.1.1, p.2⟩).2)
        invFun := fun z => ⟨⟨_, hmem z⟩, hinvU z⟩
        left_inv := fun p => by
          refine Subtype.ext (Subtype.ext ?_)
          have h : ((⟨τ.proj p.1.1, p.2⟩ : U), (φ ⟨p.1.1, p.2⟩).2) = φ ⟨p.1.1, p.2⟩ :=
            Prod.ext (Subtype.ext (hφ₁ ⟨p.1.1, p.2⟩).symm) rfl
          simp only [pr, h, φ.symm_apply_apply]
        right_inv := fun z => by
          refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
          · simp [pr, ← hφ₁]
          · simp
        continuous_toFun := ((hpr.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp (φ.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
        continuous_invFun := ((continuous_subtype_val.comp (φ.symm.continuous.comp
          (((continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_fst)).subtype_mk fun z => z.1.2).prodMk continuous_snd))).subtype_mk
              hmem).subtype_mk hinvU }
    exact ⟨W, hU.preimage continuous_subtype_val, hx, e, fun p => rfl,
      fun p u h => hφ₂ ⟨p.1.1, p.2⟩ u h⟩
  proj_smul g p := Subtype.ext (τ.proj_smul g p.1)
  smul_act g p u := Subtype.ext (τ.smul_act g p.1 u)
  continuous_smul := (τ.continuous_smul.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The inclusion of the frames over an invariant subset is a map of twistings. -/
theorem isBundleMap_restrict :
    IsBundleMap (τ.restrict S) τ (Subtype.val : S → X) (Subtype.val : τ.frames S → P) :=
  ⟨continuous_subtype_val, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- An inclusion of invariant subsets gives a map of the twistings over them. -/
theorem isBundleMap_restrict_inclusion {T : SubMulAction G X} (h : (S : Set X) ⊆ T) :
    IsBundleMap (τ.restrict S) (τ.restrict T) (fun x => ⟨x.1, h x.2⟩)
      (fun p => ⟨p.1, h p.2⟩) :=
  ⟨continuous_subtype_val.subtype_mk _, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end Restrict

end CompactOperatorBundle

end KTheory
