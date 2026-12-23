/-
Properties near the puncture along the moves that keep the surface.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.SurfaceSteps
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.CarriedCharts
import Canon.Lemmas.FurtherProofs.BorderedGlue.LowerMove
import Canon.Lemmas.FurtherProofs.BorderedGlue.MatchAdmissible
import Canon.Lemmas.FurtherProofs.BorderedGlue.NearPuncture
import Canon.Lemmas.FurtherProofs.BorderedGlue.Slide

/-!
# Properties along moves on one surface

A property that does not see the elementary moves of the right piece and holds near the puncture
of a provincially admissible diagram holds near the puncture of every diagram joined to it by
isotopies and slides through such diagrams: each move is made on the surface of a matched diagram,
on a chart whose closure keeps away from the support of the move.

## Main results

* `FurtherProofs.BorderedGlue.HoldsNearPuncture.of_isSurfaceStep`: one move or its inverse.
* `FurtherProofs.BorderedGlue.HoldsNearPuncture.of_isJoinedOnSurface`: chains of moves.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer FloerTheory.BorderedMoves
open FloerAnalysis.Isotopy (AmbientIsotopy)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {P : AnalyticBorderedDiagram W → Prop} {S T : AnalyticBorderedDiagram W}

/-- A disc end serves every diagram with the same surface, chart and α-curves. -/
theorem IsDiscEnd.curvesDiagram {H : AnalyticBorderedDiagram W} {φ : ℂ → H.Surface}
    (h : IsDiscEnd H φ) {B : BetaCurves H 1} (hx : (AlphaCurves.self H).Crosses B) :
    IsDiscEnd (FloerTheory.BorderedUniqueness.Glue.curvesDiagram (AlphaCurves.self H) B hx) φ :=
  ⟨h.continuousOn, h.injOn, h.eqOn, h.mem_closure, h.notMem_alphaSet⟩

/-- An open neighbourhood of the puncture inside a given one, in the image of another one and off
given circles. -/
theorem exists_threshold (e : SurfaceMatch S T) {N : Set S.Surface} (hN : N ∈ 𝓝 S.puncture)
    {K : Set T.Surface} (hK : IsClosed K) (hp : T.puncture ∉ K) :
    ∃ O : Set T.Surface, IsOpen O ∧ T.puncture ∈ O ∧ O ⊆ e.map '' N ∧ Disjoint O K ∧
      (∀ j, Disjoint (range (T.beta j)) O) ∧ ∀ j, Disjoint (e.map '' range (S.beta j)) O := by
  set C : Set T.Surface := K ∪ T.betaSet ∪ e.map '' S.betaSet
  have hC : IsClosed C := (hK.union (DomainFiniteness.isClosed_betaSet T)).union
    (e.map.toHomeomorph.isClosedMap _ (DomainFiniteness.isClosed_betaSet S))
  refine ⟨e.map '' interior N \ C,
    (e.map.toHomeomorph.isOpenMap _ isOpen_interior).sdiff hC, ⟨⟨S.puncture,
      mem_interior_iff_mem_nhds.2 hN, e.map_puncture⟩, ?_⟩,
    sdiff_subset.trans (image_mono interior_subset),
    disjoint_left.2 fun x hx hxK => hx.2 (Or.inl (Or.inl hxK)), fun j => ?_, fun j => ?_⟩
  · rintro ((h | h) | ⟨y, hy, hye⟩)
    · exact hp h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (T.circle_spec.1 j).2 hj T.endChart_spec.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rw [e.map.injective (hye.trans e.map_puncture.symm)] at hj
      exact disjoint_left.1 (S.circle_spec.1 j).2 hj S.endChart_spec.1
  · exact disjoint_left.2 fun x hx hxO => hxO.2 (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hx⟩)))
  · exact disjoint_left.2 fun x ⟨y, hy, hye⟩ hxO =>
      hxO.2 (Or.inr ⟨y, mem_iUnion.2 ⟨j, hy⟩, hye⟩)

/-- Sets off a set have images off every part of its image. -/
theorem disjoint_image_of_subset {X Y : Type*} {f : X → Y} (hf : Injective f) {s O : Set X}
    (h : Disjoint s O) {T : Set Y} (hT : T ⊆ f '' O) : Disjoint (f '' s) T :=
  (disjoint_image_of_injective hf h).mono_right hT

/-- **Along an isotopy of the β-circles.** -/
theorem HoldsNearPuncture.of_isBetaIsotopy (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P)
    (hS : S.IsProvinciallyAdmissible) (hT : T.IsProvinciallyAdmissible)
    (h : HoldsNearPuncture P S) (hst : IsBetaIsotopy S T) : HoldsNearPuncture P T := by
  obtain ⟨e, ha, hc, N, hN, A, σ, hσ⟩ := hst
  obtain ⟨N₀, hN₀, h⟩ := h
  obtain ⟨O, hO, hpO, hON, hOA, hOT, hOS⟩ := exists_threshold e hN₀
    isOpen_interior.isClosed_compl (not_not.2 (mem_interior_iff_mem_nhds.2 hN))
  refine ⟨O, hO.mem_nhds hpO, fun H f fa fb fc hcl ⟨φ, hφ⟩ harc => ?_⟩
  have hβ : ∀ j, Disjoint ((e.trans f).map '' range (S.beta j)) (closure H.endChart.source) :=
    fun j => by
      show Disjoint ((f.map ∘ e.map) '' range (S.beta j)) _
      rw [image_comp]
      exact disjoint_image_of_subset f.map.injective (hOS j) hcl
  obtain ⟨hg, B, hx, g, ga, gb, gc, hgm, hB⟩ := exists_carriedBeta_chart (e.trans f)
    (ha.trans fa) (hc.trans fc) fun j => (hβ j).mono_right subset_closure
  have hP : P (curvesDiagram (AlphaCurves.self H) B hx) := by
    refine h _ g ga gb gc ?_ ⟨φ, hφ.curvesDiagram hx⟩ harc
    rw [hgm]
    show _ ⊆ (f.map ∘ e.map) '' N₀
    rw [image_comp]
    exact hcl.trans (image_mono hON)
  obtain ⟨τ, hτ⟩ := fb
  have hV : closure H.endChart.source ⊆ f.map '' interior N :=
    hcl.trans (image_mono fun x hx' => not_not.1 (disjoint_left.1 hOA hx'))
  refine (iff_of_betaIsotopy hL hm htr hfi hφ B hx
    (isProvinciallyAdmissible_of_match g ga gb gc hS)
    (isProvinciallyAdmissible_of_match f fa ⟨τ, hτ⟩ fc hT)
    (fun j => hB j ▸ hβ _) (fun j => ?_) (f.map.toHomeomorph.isOpenMap _ isOpen_interior) hV
    ((conjIsotopy f.map A).restrict (image_mono interior_subset)) ?_).1 hP
  · rw [← τ.apply_symm_apply j, ← hτ]
    exact disjoint_image_of_subset f.map.injective (hOT _) hcl
  · refine Eq.trans (congrArg range (funext fun j => ?_))
      (((finCongr hg.symm).trans (σ.trans τ)).surjective.range_comp (range ∘ H.beta))
    show (conjIsotopy f.map A).map 1 '' range (B.beta j) = _
    rw [hB, show (e.trans f).map '' range (S.beta (Fin.cast hg.symm j)) =
      f.map '' (e.map '' range (S.beta (Fin.cast hg.symm j))) from image_comp f.map e.map _,
      conjIsotopy_image, hσ, hτ]
    rfl

/-- **Along a slide of the β-circles.** -/
theorem HoldsNearPuncture.of_isBetaSlide (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P) (hsl : IsThinSlideInvariant L P)
    (hS : S.IsProvinciallyAdmissible) (hT : T.IsProvinciallyAdmissible)
    (h : HoldsNearPuncture P S) (hst : IsBetaSlide S T) : HoldsNearPuncture P T := by
  obtain ⟨e, ha, hc, N, hN, A, hs₀⟩ := hst
  obtain ⟨π, -⟩ := id hs₀
  obtain ⟨C, hC, hCp, hCs⟩ := exists_pants_of_isSmoothHandleslide hs₀
  obtain ⟨N₀, hN₀, h⟩ := h
  obtain ⟨O, hO, hpO, hON, hOA, hOT, hOS⟩ := exists_threshold e hN₀
    (isOpen_interior.isClosed_compl.union hC.isClosed) (by
      rintro (h' | h')
      · exact h' (mem_interior_iff_mem_nhds.2 hN)
      · exact disjoint_left.1 hCp h' rfl)
  have hs := hCs O (hOA.mono_right subset_union_right).symm
  refine ⟨O, hO.mem_nhds hpO, fun H f fa fb fc hcl ⟨φ, hφ⟩ harc => ?_⟩
  have hβ : ∀ j, Disjoint ((e.trans f).map '' range (S.beta j)) (closure H.endChart.source) :=
    fun j => by
      show Disjoint ((f.map ∘ e.map) '' range (S.beta j)) _
      rw [image_comp]
      exact disjoint_image_of_subset f.map.injective (hOS j) hcl
  obtain ⟨hg, B, hx, g, ga, gb, gc, hgm, hB⟩ := exists_carriedBeta_chart (e.trans f)
    (ha.trans fa) (hc.trans fc) fun j => (hβ j).mono_right subset_closure
  have hP : P (curvesDiagram (AlphaCurves.self H) B hx) := by
    refine h _ g ga gb gc ?_ ⟨φ, hφ.curvesDiagram hx⟩ harc
    rw [hgm]
    show _ ⊆ (f.map ∘ e.map) '' N₀
    rw [image_comp]
    exact hcl.trans (image_mono hON)
  obtain ⟨τ, hτ⟩ := fb
  have hg' : S.genus = T.genus := Fin.equiv_iff_eq.1 ⟨π⟩
  have h1 := isSmoothHandleslide_reindex
    (δ := fun j => A.map 1 ∘ e.map ∘ S.beta (Fin.cast hg'.symm j)) (δ' := T.beta) hs
    (finCongr hg'.symm) (Equiv.refl _) (fun _ => rfl) fun _ => rfl
  have h2 := MOV.isSmoothHandleslide_map h1 f.map
  have hV : closure H.endChart.source ⊆ f.map '' interior N :=
    hcl.trans (image_mono fun x hx' => not_not.1 fun h' => disjoint_left.1 hOA hx' (Or.inl h'))
  refine of_betaSlide hL hm htr hfi hsl hφ B hx
    (isProvinciallyAdmissible_of_match g ga gb gc hS)
    (isProvinciallyAdmissible_of_match f fa ⟨τ, hτ⟩ fc hT)
    (fun j => hB j ▸ hβ _) (fun j => ?_) (f.map.toHomeomorph.isOpenMap _ isOpen_interior) hV
    ((conjIsotopy f.map A).restrict (image_mono interior_subset)) ?_ hP
  · rw [← τ.apply_symm_apply j, ← hτ]
    exact disjoint_image_of_subset f.map.injective (hOT _) hcl
  · have hγ : ∀ j, range ((conjIsotopy f.map A).map 1 ∘ B.beta j) = range (f.map ∘ A.map 1 ∘
        e.map ∘ S.beta (Fin.cast hg'.symm (finCongr (hg.symm.trans hg') j))) := fun j => by
      rw [range_comp, hB, show (e.trans f).map '' range (S.beta (Fin.cast hg.symm j)) =
        f.map '' (e.map '' range (S.beta (Fin.cast hg.symm j))) from image_comp f.map e.map _,
        conjIsotopy_image, range_comp f.map, range_comp (A.map 1), range_comp e.map]
      rfl
    obtain ⟨π', i', j', hij', hk', U', Φ', hU', hsub', hinj', hΦ', hdiff', hav', hrest'⟩ :=
      isSmoothHandleslide_reindex (δ' := H.beta) h2 (finCongr (hg.symm.trans hg')) τ hγ
        fun j => by rw [range_comp, hτ]
    exact ⟨π', i', j', hij', hk', U', Φ', hU', hsub', hinj', hΦ', hdiff', hav'.mono_right hcl,
      hrest'⟩

/-- **Along a slide of the α-curves**, given on the second surface off an open set about the
puncture. -/
theorem HoldsNearPuncture.of_slide (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P)
    (hlo : IsLowerSlideInvariant L P) (hS : S.IsProvinciallyAdmissible)
    (hT : T.IsProvinciallyAdmissible) (h : HoldsNearPuncture P S) (e : SurfaceMatch S T)
    (hb : e.MatchesBeta) {K : Set T.Surface} (hK : IsClosed K) (hp : T.puncture ∉ K)
    (hs : IsSlideOff Kᶜ T.alpha T.arc (fun i => e.map ∘ S.alpha i) fun i => e.map ∘ S.arc i) :
    HoldsNearPuncture P T := by
  obtain ⟨N₀, hN₀, h⟩ := h
  obtain ⟨O, hO, hpO, hON, hOK, hOT, hOS⟩ := exists_threshold e hN₀ hK hp
  refine ⟨O, hO.mem_nhds hpO, fun H f fa fb fc hcl ⟨φ, hφ⟩ harc => ?_⟩
  obtain ⟨σ, hσ⟩ := fa
  have hn : S.alphaCount = H.alphaCount := by
    obtain ⟨τ, -⟩ := hb.trans fb
    exact Nat.add_left_cancel (Fin.equiv_iff_eq.1 ⟨τ⟩)
  have hW : IsOpen (f.map '' Kᶜ) := f.map.toHomeomorph.isOpenMap _ hK.isOpen_compl
  have hclW : closure H.endChart.source ⊆ f.map '' Kᶜ :=
    hcl.trans (image_mono fun x hx => disjoint_left.1 hOK hx)
  have hs' : IsSlideOff (f.map '' Kᶜ) H.alpha H.arc (fun i => (e.trans f).map ∘ S.alpha i)
      fun i => (e.trans f).map ∘ S.arc i :=
    (hs.map f.map).congr σ.symm (Equiv.refl _)
      (fun i => by rw [range_comp, hσ, σ.apply_symm_apply]) (fun _ => rfl)
      (fun i => by rw [range_comp]; exact (fc i).symm) fun _ => rfl
  obtain ⟨hc', hα'⟩ := hs'.inter_eq
  have hsrc : H.endChart.source ⊆ f.map '' Kᶜ := subset_closure.trans hclW
  obtain ⟨A, hx, g, ga, gb, gc, hgm, hA, hA'⟩ := exists_carriedAlpha_chart (e.trans f) hn
    (hb.trans fb) (fun i => disjoint_left.2 fun y hy hys => by
      obtain ⟨u, rfl⟩ : y ∈ range ((e.trans f).map ∘ S.alpha i) := by rwa [range_comp]
      obtain ⟨j, t, ht⟩ := mem_iUnion.1 (hα'.le ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hsrc hys⟩).1
      exact disjoint_left.1 (H.circle_spec.2.1 j).2 ⟨t, ht⟩ hys)
    fun i => by
      rw [← range_comp, ← inter_eq_right.2 hsrc, ← inter_assoc, ← inter_assoc, hc' i]
  have hsA : IsSlideOff (f.map '' Kᶜ) H.alpha H.arc A.alpha A.arc :=
    hs'.congr (Equiv.refl _) (finCongr hn) (fun _ => rfl)
      (fun i => by rw [hA, range_comp]; rfl) (fun _ => rfl) fun i => by rw [hA', range_comp]
  have hadm := isProvinciallyAdmissible_of_match g ga gb gc hS
  have hH := isProvinciallyAdmissible_of_match f ⟨σ, hσ⟩ fb fc hT
  obtain ⟨τ, hτ⟩ := fb
  obtain ⟨X, g', ga', gb', gc', hclX, hψ, hXarc, himp⟩ := exists_match_of_slide hL hm htr hfi hlo hφ
    hx hH hadm (fun j => by
      rw [← τ.apply_symm_apply j, ← hτ]
      exact disjoint_image_of_subset f.map.injective (hOT _) hcl) harc hW hclW hsA
  refine himp (h X (g.trans g') (ga.trans ga') (gb.trans gb') (gc.trans gc') ?_ hψ hXarc)
  show _ ⊆ (g'.map ∘ g.map) '' N₀
  rw [image_comp]
  refine hclX _ ?_
  rw [hgm]
  show _ ⊆ (f.map ∘ e.map) '' N₀
  rw [image_comp]
  exact hcl.trans (image_mono hON)

/-- A slide of α-curves keeps to a closed set off the puncture, read from the second diagram. -/
theorem exists_isSlideOff (hst : IsAlphaSlide S T ∨ IsArcSlide S T) :
    ∃ e : SurfaceMatch S T, e.MatchesBeta ∧ ∃ K, IsClosed K ∧ T.puncture ∉ K ∧
      IsSlideOff Kᶜ T.alpha T.arc (fun i => e.map ∘ S.alpha i) fun i => e.map ∘ S.arc i := by
  rcases hst with ⟨e, hb, hc, hs⟩ | ⟨e, hb, ha, i, j, U, g, hl, hU, hsub, hinj, hg, hdiff, hgj,
    hp, hli, haj, h2, hpr, hout⟩
  · obtain ⟨C, hC, hCp, hCs⟩ := exists_pants_of_isSmoothHandleslide hs
    refine ⟨e, hb, C, hC.isClosed, fun h => disjoint_left.1 hCp h (Or.inl rfl), ?_⟩
    have harc : ∀ i, range (e.map ∘ S.arc i) = range (T.arc i) := fun i => by
      rw [range_comp]
      exact hc i
    refine IsSlideOff.symm (Or.inl ⟨fun i => (harc i).symm, hCs _ ?_⟩) T.circle_spec.2.2.2
    simp only [harc]
    exact disjoint_union_right.2 ⟨disjoint_compl_right, hCp.mono_right subset_union_right⟩
  · obtain ⟨σ, hσ⟩ := ha
    refine ⟨e, hb, g '' slideAnnulus, ?_, hp, Or.inr ⟨?_, i, j, U, g, fun i' h' => ?_, hU, hsub,
      hinj, hg, hdiff, hgj, disjoint_compl_right, hli, haj, Or.inr ?_, ?_⟩⟩
    · have hc : IsCompact slideAnnulus :=
        (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
          (isClosed_Icc.preimage continuous_norm) fun z hz => mem_closedBall_zero_iff.2 hz.2
      exact (hc.image_of_continuousOn (hg.continuousOn.mono hsub)).isClosed
    · exact (congrArg range (funext fun i => (range_comp e.map _).trans (hσ i))).trans
        (σ.surjective.range_comp (range ∘ T.alpha))
    · rw [range_comp]
      exact hl i' h'
    · rw [range_comp]
      exact ⟨h2, hpr⟩
    · rw [range_comp]
      exact hout.symm

/-- **Along one move that keeps the surface, in either direction.** -/
theorem HoldsNearPuncture.of_isSurfaceStep (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P) (hsl : IsThinSlideInvariant L P)
    (hlo : IsLowerSlideInvariant L P) (hS : S.IsProvinciallyAdmissible)
    (hT : T.IsProvinciallyAdmissible) (h : HoldsNearPuncture P S)
    (hst : IsSurfaceStep S T ∨ IsSurfaceStep T S) : HoldsNearPuncture P T := by
  rcases hst with hst | hst <;> rcases hst with hb | ha | hb | hl
  · exact h.of_isBetaIsotopy hL hm htr hfi hS hT hb
  · exact h.of_isBetaIsotopy hL hm htr hfi hS hT (isBetaIsotopy_of_isAlphaIsotopy ha)
  · exact h.of_isBetaSlide hL hm htr hfi hsl hS hT hb
  · obtain ⟨e, hb, K, hK, hp, hs⟩ := exists_isSlideOff hl
    exact h.of_slide hL hm htr hfi hlo hS hT e hb hK hp hs
  · exact h.of_isBetaIsotopy hL hm htr hfi hS hT hb.symm
  · exact h.of_isBetaIsotopy hL hm htr hfi hS hT (isBetaIsotopy_of_isAlphaIsotopy ha).symm
  · exact h.of_isBetaSlide hL hm htr hfi hsl hS hT hb.symm
  · -- the slide read on the other surface and undone
    obtain ⟨e, hb, K, hK, hp, hs⟩ := exists_isSlideOff hl
    have hinv : ∀ s : Set T.Surface, e.map.symm '' (e.map '' s) = s := fun s => by
      simp [image_image]
    refine h.of_slide hL hm htr hfi hlo hS hT e.symm hb.symm (K := e.map.symm '' K)
      (e.map.symm.toHomeomorph.isClosedMap _ hK) ?_ ?_
    · rintro ⟨y, hy, hye⟩
      refine hp ?_
      rwa [← e.map_puncture, ← show e.map.symm y = T.puncture from hye, e.map.apply_symm_apply]
    · have h1 := hs.map e.map.symm
      rw [show ⇑e.map.symm '' Kᶜ = (⇑e.map.symm '' K)ᶜ from
        image_compl_eq e.map.symm.bijective] at h1
      refine ((h1.congr (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
        (fun i => ?_) (fun _ => rfl) fun i => ?_).symm T.circle_spec.2.2.2)
      · show range (T.alpha i) = range (e.map.symm ∘ e.map ∘ T.alpha i)
        rw [range_comp e.map.symm, range_comp e.map, hinv]
      · show range (T.arc i) = range (e.map.symm ∘ e.map ∘ T.arc i)
        rw [range_comp e.map.symm, range_comp e.map, hinv]

/-- **Along chains of moves.**  A property that holds near the puncture of a provincially
admissible diagram and does not see the moves holds near the puncture of every diagram joined to
it on one surface. -/
theorem HoldsNearPuncture.of_isJoinedOnSurface (hL : L.IsAdmissible)
    (hm : IsRangeInvariant L P) (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P)
    (hsl : IsThinSlideInvariant L P) (hlo : IsLowerSlideInvariant L P)
    (hS : S.IsProvinciallyAdmissible) (h : HoldsNearPuncture P S) (hj : IsJoinedOnSurface S T) :
    HoldsNearPuncture P T := by
  suffices T.IsProvinciallyAdmissible ∧ HoldsNearPuncture P T from this.2
  induction hj with
  | refl => exact ⟨hS, h⟩
  | tail _ hst ih => exact ⟨hst.1, ih.2.of_isSurfaceStep hL hm htr hfi hsl hlo ih.1 hst.1 hst.2⟩

end FurtherProofs.BorderedGlue

end
