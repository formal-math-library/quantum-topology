/-
Curves which cut a surface into annuli are essential off a disc.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Essential
import Canon.Lemmas.Surface.GenusReduction

/-!
# Curves off a disc

A curve of a closed surface which leaves annuli is essential in the complement of every closed disc
off it.

## Main results

* `FurtherTheorems.MaximalMarkings.isEssentialCurve_compl_disc`
-/

open Metric Set Surface Topology
open BordismPresentation.Markings (eq_of_isOfType isOpen_image_of_injOn isOfType_unitDisc
  isOfType_puncturedDisc)

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {S : Type*} [TopologicalSpace S] [T2Space S] {d : Set S}

/-- A closed disc is removed. -/
theorem isOfType_compl_disc {g p : ℕ} (hS : IsOfType S g 0 p) {ψ : ℂ → S}
    (hψ : IsOpenEmbedding ψ) : IsOfType ↥(ψ '' closedBall 0 1)ᶜ g 0 (p + 1) := by
  obtain ⟨e⟩ := RadialCollapse.nonempty_homeomorph_compl_closedBall hψ isClosed_empty
    (disjoint_empty _)
  have h := hS.compl_finset {ψ 0}
  rw [Finset.card_singleton] at h
  refine h.of_homeomorph ((Homeomorph.setCongr (s := {x | x ∉ ({ψ 0} : Finset S)})
    (t := ({ψ 0} ∪ ∅ : Set S)ᶜ) (by ext x; simp)).trans (e.symm.trans (Homeomorph.setCongr ?_)))
  rw [union_empty]

/-- A region of the plane embedded off a closed set `D` with its boundary on a curve is a component
of the complement of both. -/
theorem exists_side [CompactSpace S] (hp : ∀ x : S, IsPlanarAt x) {D : Set S} {K O : Set ℂ}
    (hO : IsOpen O) (hOK : O ⊆ K) (hconn : IsConnected O) {f : ↥K → ↥Dᶜ}
    (hf : IsClosedEmbedding f) (hfd : f '' {z | (z : ℂ) ∉ O} = Subtype.val ⁻¹' d)
    (hDd : Disjoint D d) :
    ∃ V : Set S, IsOpen V ∧ IsConnected V ∧ Disjoint V D ∧ V ⊆ dᶜ ∧
      (∀ x ∈ closure V, x ∉ D → x ∉ d → x ∈ V) ∧ Nonempty (↥O ≃ₜ ↥V) ∧
        (IsClosed (V ∪ d) → IsCompact K) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  let G : ℂ → S := fun z => if h : z ∈ K then (f ⟨z, h⟩ : S) else f ⟨z₀, hOK hz₀⟩
  have hG : ∀ z (h : z ∈ K), G z = f ⟨z, h⟩ := fun z h => dif_pos h
  have hGc : ContinuousOn G O := by
    refine ContinuousOn.mono ?_ hOK
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hf.continuous).congr fun z => (hG z z.2).symm
  have hGi : InjOn G O := fun a ha b hb e => by
    rw [hG a (hOK ha), hG b (hOK hb)] at e
    exact congrArg Subtype.val (hf.injective (Subtype.ext e))
  have hmem : ∀ z : ↥K, (f z : S) ∈ d → (z : ℂ) ∉ O := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.1 hfd (f z)).2 hz
    exact hf.injective hwz ▸ hw
  have hrange : ∀ (x) (hx : x ∉ D), (⟨x, hx⟩ : ↥Dᶜ) ∈ range f ↔ x ∈ G '' O ∪ d := by
    refine fun x hx => ⟨?_, ?_⟩
    · rintro ⟨⟨z, hz⟩, e⟩
      by_cases hzO : z ∈ O
      · exact .inl ⟨z, hzO, (hG z hz).trans (congrArg Subtype.val e)⟩
      · exact .inr ((Set.ext_iff.1 hfd ⟨x, hx⟩).1 ⟨_, hzO, e⟩)
    · rintro (⟨z, hz, rfl⟩ | hxd)
      · exact ⟨⟨z, hOK hz⟩, Subtype.ext (hG z (hOK hz)).symm⟩
      · obtain ⟨z, -, e⟩ := (Set.ext_iff.1 hfd ⟨x, hx⟩).2 hxd
        exact ⟨z, e⟩
  have hVD : Disjoint (G '' O) D := disjoint_left.2 (by
    rintro _ ⟨z, hz, rfl⟩ h
    rw [hG z (hOK hz)] at h
    exact (f ⟨z, hOK hz⟩).2 h)
  refine ⟨G '' O, isOpen_image_of_injOn hO hGc hGi fun z _ => hp _, hconn.image G hGc, hVD, ?_,
    fun x hx hxD hxd => ?_, ?_, fun h => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hzd
    rw [hG z (hOK hz)] at hzd
    exact hmem _ hzd hz
  · refine ((hrange x hxD).1 ?_).resolve_right hxd
    rw [← hf.isClosed_range.closure_eq, closure_subtype]
    refine closure_mono ?_ hx
    exact fun y hy => ⟨⟨y, fun h => disjoint_left.1 hVD hy h⟩, (hrange y _).2 (.inl hy), rfl⟩
  · have hemb : IsEmbedding fun z : ↥O => (f ⟨z, hOK z.2⟩ : S) :=
      IsEmbedding.subtypeVal.comp (hf.isEmbedding.comp (IsEmbedding.inclusion hOK))
    refine ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, hG z (hOK z.2)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hG z (hOK hz)).symm⟩
  · have hcomp := h.isCompact
    have : Subtype.val '' range f = G '' O ∪ d := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (hrange x x.2).1 hx
      · have hxD : x ∉ D := hx.elim (fun h => disjoint_left.1 hVD h) fun h h' =>
          disjoint_left.1 hDd h' h
        exact ⟨⟨x, hxD⟩, (hrange x hxD).2 hx, rfl⟩
    rw [← this, ← IsEmbedding.subtypeVal.isCompact_iff, ← image_univ,
      ← hf.isEmbedding.isCompact_iff] at hcomp
    exact isCompact_iff_isCompact_univ.2 hcomp

/-- A region of the plane embedded off a disc, with its boundary on a curve which leaves annuli,
is an annulus with another hole or a compact annulus. -/
theorem isOfType_of_side [CompactSpace S] (hp : ∀ x : S, IsPlanarAt x) (hd : IsClosed d)
    (hda : ∀ x ∉ d, IsOfType ↥(connectedComponentIn dᶜ x) 0 0 2) {ψ : ℂ → S}
    (hψ : IsOpenEmbedding ψ) (hψd : range ψ ⊆ dᶜ) {K O : Set ℂ} (hO : IsOpen O)
    (hOK : O ⊆ K) (hconn : IsConnected O) {f : ↥K → ↥(ψ '' closedBall 0 1)ᶜ}
    (hf : IsClosedEmbedding f) (hfd : f '' {z | (z : ℂ) ∉ O} = Subtype.val ⁻¹' d) :
    IsOfType ↥O 0 0 3 ∨ IsOfType ↥O 0 0 2 ∧ IsCompact K := by
  set D := ψ '' closedBall 0 1
  have hDψ : D ⊆ range ψ := image_subset_range _ _
  obtain ⟨V, hVo, hVc, hVD, hVd, hcl, ⟨e⟩, hK⟩ := exists_side hp hO hOK hconn hf hfd
    (subset_compl_iff_disjoint_right.1 (hDψ.trans hψd))
  obtain ⟨x, hx⟩ := hVc.nonempty
  have hT := hda x (hVd hx)
  set W := connectedComponentIn dᶜ x
  have hVW : V ⊆ W := hVc.isPreconnected.subset_connectedComponentIn hx hVd
  have hsub : IsPreconnected (W \ D) → W \ D = V := fun h =>
    (h.subset_of_closure_inter_subset hVo ⟨x, ⟨hVW hx, disjoint_left.1 hVD hx⟩, hx⟩
      fun y ⟨hy, hyW, hyD⟩ => hcl y hy hyD (connectedComponentIn_subset _ _ hyW)).antisymm
        fun y hy => ⟨hVW hy, disjoint_left.1 hVD hy⟩
  by_cases h : Disjoint (range ψ) W
  · have hWD : W \ D = W := sdiff_eq_left.2 (h.mono_left hDψ).symm
    have hWV : W = V := hWD.symm.trans (hsub (hWD.symm ▸ isPreconnected_connectedComponentIn))
    refine .inr ⟨(hT.of_homeomorph (Homeomorph.setCongr hWV)).of_homeomorph e.symm, hK ?_⟩
    refine isClosed_of_closure_subset fun y hy => ?_
    rw [closure_union, hd.closure_eq] at hy
    refine hy.elim (fun hy => or_iff_not_imp_right.2 fun hyd => hcl y hy (fun hyD => ?_) hyd) .inr
    obtain ⟨w, hw, hwV⟩ := mem_closure_iff.1 hy _ hψ.isOpen_range (hDψ hyD)
    exact disjoint_left.1 h hw (hVW hwV)
  · obtain ⟨y, hy, hyW⟩ := not_disjoint_iff.1 h
    have hψW : ∀ z, ψ z ∈ W := fun z => (connectedComponentIn_eq hyW).symm.subset
      ((isPreconnected_range hψ.continuous).subset_connectedComponentIn hy hψd (mem_range_self z))
    have h3 := isOfType_compl_disc hT (ψ := codRestrict ψ W hψW)
      ⟨hψ.isEmbedding.codRestrict _ _, by
        convert hψ.isOpen_range.preimage continuous_subtype_val
        ext w
        simp⟩
    have hWD : Subtype.val '' (codRestrict ψ W hψW '' closedBall 0 1)ᶜ = W \ D := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe, ← image_comp]
      rfl
    have := h3.connectedSpace
    have hV := hsub (hWD ▸ (isPreconnected_iff_preconnectedSpace.2 inferInstance).image _
      continuous_subtype_val.continuousOn)
    exact .inl ((h3.of_homeomorph ((IsEmbedding.subtypeVal.comp
      IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr
        (by rw [range_comp, Subtype.range_coe, hWD, hV])))).of_homeomorph e.symm)

/-- **A curve which leaves annuli is essential off a disc.** -/
theorem isEssentialCurve_compl_disc [CompactSpace S] (hp : ∀ x : S, IsPlanarAt x)
    (hd : IsSimpleClosedCurve d) (hda : ∀ x ∉ d, IsOfType ↥(connectedComponentIn dᶜ x) 0 0 2)
    {ψ : ℂ → S} (hψ : IsOpenEmbedding ψ) (hψd : range ψ ⊆ dᶜ) :
    IsEssentialCurve (Subtype.val ⁻¹' d : Set ↥(ψ '' closedBall 0 1)ᶜ) := by
  obtain ⟨γ, hγ, hγd⟩ := id hd
  have hdc : IsClosed d := hγd ▸ (isCompact_range hγ.continuous).isClosed
  have hγU : ∀ z, γ z ∈ (ψ '' closedBall 0 1)ᶜ := fun z h =>
    hψd (image_subset_range _ _ h) (hγd ▸ mem_range_self z)
  refine ⟨⟨_, hγ.codRestrict _ hγU, ?_⟩, ?_, ?_⟩
  · ext x
    simp only [mem_range, mem_preimage, ← hγd]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  · rintro ⟨f, hf, hfc⟩
    have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hset : {z : ↥(closedBall (0 : ℂ) 1) | (z : ℂ) ∉ ball (0 : ℂ) 1} =
        {z : ↥(closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1} := by
      ext ⟨z, hz⟩
      rw [mem_closedBall_zero_iff] at hz
      simp only [mem_ofPred_eq, mem_ball_zero_iff, not_lt]
      exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
    rcases isOfType_of_side hp hdc hda hψ hψd isOpen_ball ball_subset_closedBall
      ((convex_ball _ _).isConnected ⟨0, by simp⟩)
      (hf.continuous.isClosedEmbedding hf.injective) (by rw [hset, hfc]) with h | ⟨h, -⟩
    all_goals
      have := (eq_of_isOfType isOfType_unitDisc h).2
      omega
  · rintro ⟨f, hf, hfc⟩
    have hset : {z : ↥(closedBall (0 : ℂ) 1 \ {0}) | (z : ℂ) ∉ ball (0 : ℂ) 1 \ {0}} =
        {z : ↥(closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ = 1} := by
      ext ⟨z, hz, hz0⟩
      rw [mem_closedBall_zero_iff] at hz
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, hz0, not_false_iff, and_true,
          not_lt]
      exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
    rcases isOfType_of_side hp hdc hda hψ hψd (isOpen_ball.sdiff isClosed_singleton)
      (sdiff_subset_sdiff_left ball_subset_closedBall)
      (isConnected_iff_connectedSpace.2 (IsOfType.connectedSpace isOfType_puncturedDisc)) hf
      (by rw [hset, hfc]) with h | ⟨-, h⟩
    · have := (eq_of_isOfType isOfType_puncturedDisc h).2
      omega
    · refine (h.isClosed.closure_eq.subset (closure_mono (sdiff_subset_sdiff_left
        ball_subset_closedBall) ?_)).2 (mem_singleton (0 : ℂ))
      exact (dense_compl_singleton 0).open_subset_closure_inter isOpen_ball (mem_ball_self one_pos)

end FurtherTheorems.MaximalMarkings
