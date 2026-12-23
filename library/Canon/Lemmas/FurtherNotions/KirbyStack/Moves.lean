/-
Stacking relative 2-handlebodies respects 2-equivalence.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition
import Canon.Lemmas.Skein.BandFamilyUnion

/-!
# Stacking respects 2-equivalence

When one of two relative 2-handlebodies undergoes an isotopy, a slide or the addition of a
cancelling pair, so does the composite.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.TwoEquivalent.stack`: composites of 2-equivalent
  relative 2-handlebodies are 2-equivalent.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- An embedding carries isotopies of bands to isotopies of bands, also beside a fixed framed link
outside its range. -/
theorem bandIsotopic_image_union [BoundarylessManifold J N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hi : Injective f) (hd : ∀ x, Injective (mfderiv I J f x)) {C : FramedLink J N}
    (hC : Disjoint (range f) C) {L L' : FramedLink I M} (h : L.BandIsotopic L')
    {K K' : FramedLink J N} (hK : (K : Set N) = f '' L ∪ C) (hK' : (K' : Set N) = f '' L' ∪ C) :
    K.BandIsotopic K' := by
  obtain ⟨n, F, hF, hb, e0, e1⟩ := h
  obtain ⟨m, c, hc, hCc⟩ := C.exists_bands
  have hCc : (C : Set N) = bandSet c := hCc
  have hG : IsBandDeformation J fun u i p => f (F u i p) :=
    ⟨fun i => hf.comp (hF i), fun u hu => (hb u hu).comp_of_injOn hf hi.injOn (fun x _ => hd x)
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  have hG' : IsBandDeformation J fun _ : ℝ => c :=
    ⟨fun i => (hc.1 i).comp contDiff_snd.contMDiff, fun _ _ => hc⟩
  refine (hG.append hG' fun u _ => ?_).bandIsotopic ?_ ?_
  · rw [bandSet_comp, ← hCc]
    exact hC.mono_left (image_subset_range _ _)
  · rw [bandSet_append, bandSet_comp, ← hCc, ← e0, hK]
  · rw [bandSet_append, bandSet_comp, ← hCc, ← e1, hK']

/-- The image of a framed link under an embedding and a framed link outside the range form a framed
link. -/
theorem exists_coe_eq_image_union [BoundarylessManifold J N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hi : Injective f) (hd : ∀ x, Injective (mfderiv I J f x)) {C : FramedLink J N}
    (hC : Disjoint (range f) C) (L : FramedLink I M) :
    ∃ K : FramedLink J N, (K : Set N) = f '' L ∪ C := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands_image hf hi.injOn (fun x _ => hd x)
    fun _ _ => BoundarylessManifold.isInteriorPoint (I := J)
  obtain ⟨m, c, hc, hCc⟩ := C.exists_bands
  have hCc : (C : Set N) = bandSet c := hCc
  have := C.isManifold
  have := C.t2Space
  refine ⟨⟨_, n + m, Fin.append b c, hb.append hc ?_, rfl⟩,
    (bandSet_append b c).trans (congrArg₂ (· ∪ ·) hL.symm hCc.symm)⟩
  rw [← hL, ← hCc]
  exact hC.mono_left (image_subset_range _ _)

/-- An embedding carries isotopic framed links to isotopic ones, also beside a fixed framed link
outside its range. -/
theorem isotopicB_image_union [BoundarylessManifold J N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hi : Injective f) (hd : ∀ x, Injective (mfderiv I J f x)) {C : FramedLink J N}
    (hC : Disjoint (range f) C) {L L' : FramedLink I M} (h : L.IsotopicB L')
    {K K' : FramedLink J N} (hK : (K : Set N) = f '' L ∪ C) (hK' : (K' : Set N) = f '' L' ∪ C) :
    K.IsotopicB K' := by
  induction h generalizing K K' with
  | rel L L' h => exact (bandIsotopic_image_union hf hi hd hC h hK hK').isotopic
  | refl L =>
    obtain rfl : K = K' := FramedLink.ext (hK.trans hK'.symm)
    exact .refl _
  | symm L L' _ ih => exact (ih hK' hK).symm
  | trans L L' L'' _ _ ih ih' =>
    obtain ⟨K₀, hK₀⟩ := exists_coe_eq_image_union hf hi hd hC L'
    exact (ih hK hK₀).trans _ _ _ (ih' hK₀ hK')

/-- An embedding carries slides to slides, also beside a fixed framed link outside its range. -/
theorem IsLinkSlide.image_union [BoundarylessManifold J N] {f : M → N} (hf : ContMDiff I J ∞ f)
    (hi : Injective f) (hd : ∀ x, Injective (mfderiv I J f x)) {C : FramedLink J N}
    (hC : Disjoint (range f) C) {L L' : FramedLink I M} (h : IsLinkSlide L L')
    {K K' : FramedLink J N} (hK : (K : Set N) = f '' L ∪ C) (hK' : (K' : Set N) = f '' L' ∪ C) :
    IsLinkSlide K K' := by
  obtain ⟨p, U, D, hU, hdU, hp, hpd, hpi, hD, hL, hL'⟩ := h
  obtain ⟨D', hD'⟩ := exists_coe_eq_image_union hf hi hd hC D
  refine ⟨f ∘ p, U, D', hU, hdU, hf.comp_contMDiffOn hp, fun z hz => ?_, hi.comp_injOn hpi, ?_, ?_,
    ?_⟩
  · rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      ((hp.contMDiffAt (hU.mem_nhds (hdU hz))).mdifferentiableAt (by simp))]
    exact (hd _).comp (hpd z hz)
  · rw [hD', image_comp]
    exact (disjoint_image_of_injective hi hD).union_left
      (hC.symm.mono_right (image_subset_range _ _))
  · rw [hK, hL, hD', Set.image_union, image_comp, union_right_comm]
  · rw [hK', hL', hD', Set.image_union, image_comp, union_right_comm]

end Image

namespace OneHandlebody

variable {s t u : ℕ} (V : OneHandlebody s t) (V' : OneHandlebody t u)

/-- The two parts of a composite are disjoint. -/
theorem disjoint_range_map :
    Disjoint (range (V.isEmbedding_id V').map) (range (V.isEmbedding_raise V').map) := by
  rw [← image_univ, ← image_univ, ← Region.disjoint_trace_iff, Region.IsEmbedding.trace_image,
    Region.IsEmbedding.trace_image, image_id, disjoint_left]
  rintro _ hp ⟨q, hq, rfl⟩
  have h1 := ((mem_region_carrier V).1 (Region.trace_subset _ hp).1).2
  have h2 := ((mem_region_carrier V').1 (Region.trace_subset _ hq).1).1
  rw [raise_apply_two] at h1
  linarith

end OneHandlebody

namespace Handlebody

variable {s t u : ℕ} {W W₁ : Handlebody s t} {W' W₁' : Handlebody t u}

/-- A slide of the first handlebody is a slide of the composite. -/
theorem IsSlide.stack_right (h : W.IsSlide W₁) (W' : Handlebody t u) :
    (W.stack W').IsSlide (W₁.stack W') := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨((W.withLink L).stack W').link, hL.image_union
    (W.isEmbedding_id W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_id W'.toOneHandlebody).injective_map
    (W.isEmbedding_id W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_raise W'.toOneHandlebody).mapLink W'.link)
    ((W.disjoint_range_map W'.toOneHandlebody).mono_right (image_subset_range _ _)) rfl rfl, rfl⟩

/-- A slide of the second handlebody is a slide of the composite. -/
theorem IsSlide.stack_left (W : Handlebody s t) (h : W'.IsSlide W₁') :
    (W.stack W').IsSlide (W.stack W₁') := by
  obtain ⟨L, hL, rfl⟩ := h
  refine ⟨(W.stack (W'.withLink L)).link, hL.image_union
    (W.isEmbedding_raise W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_raise W'.toOneHandlebody).injective_map
    (W.isEmbedding_raise W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_id W'.toOneHandlebody).mapLink W.link)
    ((W.disjoint_range_map W'.toOneHandlebody).symm.mono_right (image_subset_range _ _))
    (union_comm _ _) (union_comm _ _), rfl⟩

/-- If the link of the first handlebody is replaced by an isotopic one, the composites are
isotopic. -/
theorem isIsotopic_stack_right_of_isotopicB (W : Handlebody s t)
    {L : FramedLink (𝓡 3) W.region.Front} (h : W.link.IsotopicB L) (W' : Handlebody t u) :
    (W.stack W').IsIsotopic ((W.withLink L).stack W') :=
  Or.inr ⟨((W.withLink L).stack W').link, isotopicB_image_union
    (W.isEmbedding_id W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_id W'.toOneHandlebody).injective_map
    (W.isEmbedding_id W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_raise W'.toOneHandlebody).mapLink W'.link)
    ((W.disjoint_range_map W'.toOneHandlebody).mono_right (image_subset_range _ _)) h rfl rfl, rfl⟩

/-- If the link of the second handlebody is replaced by an isotopic one, the composites are
isotopic. -/
theorem isIsotopic_stack_left_of_isotopicB (W : Handlebody s t) (W' : Handlebody t u)
    {L : FramedLink (𝓡 3) W'.region.Front} (h : W'.link.IsotopicB L) :
    (W.stack W').IsIsotopic (W.stack (W'.withLink L)) :=
  Or.inr ⟨(W.stack (W'.withLink L)).link, isotopicB_image_union
    (W.isEmbedding_raise W'.toOneHandlebody).contMDiff_map
    (W.isEmbedding_raise W'.toOneHandlebody).injective_map
    (W.isEmbedding_raise W'.toOneHandlebody).injective_mfderiv_map
    (C := (W.isEmbedding_id W'.toOneHandlebody).mapLink W.link)
    ((W.disjoint_range_map W'.toOneHandlebody).symm.mono_right (image_subset_range _ _)) h
    (union_comm _ _) (union_comm _ _), rfl⟩

/-! ### Isotopies of the front face -/

/-- An isotopy of the lower front face is an isotopy of the stacked face. -/
theorem IsFaceIsotopy.stack_right {h h' k : ℝ} {F : ℝ → Space → Space} (hk : 1 ≤ k)
    (hF : IsFaceIsotopy s t h h' F) (u : ℕ) : IsFaceIsotopy s u (h + k) (h' + k) F where
  contDiff := hF.contDiff
  zero := hF.zero
  exists_inverse := hF.exists_inverse
  floor := hF.floor
  ceiling := by
    obtain ⟨c, hc, hFc⟩ := hF.ceiling
    refine ⟨c, by rw [hc]; ring, fun u p hp => hFc u p (Or.inl ?_)⟩
    obtain hp | hp := hp
    · have hp : h + k ≤ p 2 := hp
      exact show h ≤ p 2 by linarith
    · have := abs_le.1 (abs_sub_le_of_mem_balls hp)
      exact show h ≤ p 2 by linarith

/-- An isotopy of the upper front face, raised, is an isotopy of the stacked face. -/
theorem IsFaceIsotopy.stack_left {h k k' : ℝ} {F : ℝ → Space → Space} (hh : 1 ≤ h)
    (hF : IsFaceIsotopy t u k k' F) (s : ℕ) :
    IsFaceIsotopy s u (h + k) (h + k') fun x p => raise h (F x (raise (-h) p)) where
  contDiff := (contDiff_raise h).comp (hF.contDiff.comp
    (contDiff_fst.prodMk ((contDiff_raise (-h)).comp contDiff_snd)))
  zero := by
    ext1 p
    rw [hF.zero, id, raise_raise, neg_add_cancel, raise_zero]
  exists_inverse x := by
    obtain ⟨G, hG, h1, h2⟩ := hF.exists_inverse x
    refine ⟨fun p => raise h (G (raise (-h) p)),
      (contDiff_raise h).comp (hG.comp (contDiff_raise (-h))), fun p => ?_, fun p => ?_⟩
    · simp only [raise_raise, add_neg_cancel, raise_zero, id, h1 _, neg_add_cancel]
    · simp only [raise_raise, add_neg_cancel, raise_zero, id, h2 _, neg_add_cancel]
  floor x p hp := by
    have hp2 : p 2 ≤ h := by
      obtain hp | hp := hp
      · exact le_trans hp (by linarith)
      · have := abs_le.1 (abs_sub_le_of_mem_balls hp)
        linarith
    rw [hF.floor x _ (Or.inl (show raise (-h) p 2 ≤ 0 by rw [raise_apply_two]; linarith)),
      raise_raise, neg_add_cancel, raise_zero, id]
  ceiling := by
    obtain ⟨c, hc, hFc⟩ := hF.ceiling
    refine ⟨c, by rw [hc]; ring, fun x p hp => ?_⟩
    rw [hFc x (raise (-h) p), raise_raise, raise_raise]
    · congr 1
      ring
    · refine hp.imp (fun hp => ?_) fun hp => ?_
      · have hp : h + k ≤ p 2 := hp
        exact show k ≤ raise (-h) p 2 by rw [raise_apply_two]; linarith
      · obtain ⟨φ, hφ, b, v, hv, rfl⟩ := hp
        refine ⟨fun b v => raise (-h) (φ b v), ?_, b, v, hv, rfl⟩
        have e := raiseFeet_standardFeet (-h) u (h + k)
        rw [add_neg_cancel_comm] at e
        exact e.le (mem_image_of_mem _ hφ)

/-- Composites with isotopic first handlebodies are isotopic. -/
theorem IsIsotopic.stack_right (h : W.IsIsotopic W₁) (W' : Handlebody t u) :
    (W.stack W').IsIsotopic (W₁.stack W') := by
  obtain ⟨F, hF, h1, h2, h3⟩ | ⟨L, hL, rfl⟩ := h
  swap
  · exact isIsotopic_stack_right_of_isotopicB W hL W'
  obtain ⟨c, hc, hFc⟩ := hF.ceiling
  have key : ∀ p ∈ {p : Space | W.height ≤ p 2} ∪ balls (standardFeet t W.height),
      F 1 p = raise (W₁.height - W.height) p := fun p hp => by rw [hFc 1 p hp, hc]
  have hs : ∀ i < t, ∀ b, EqOn (standardFoot i W₁.height b) (F 1 ∘ standardFoot i W.height b)
      (closedBall 0 2) := fun i hi b v hv => by
    rw [comp_apply, key _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)]
    exact (congrFun (congrFun ((raise_standardFoot _ i W.height).trans
      (congrArg (standardFoot i) (add_sub_cancel _ _))) b) v).symm
  have hW : ∀ p : Space, 0 ≤ p 2 → F 1 (raise W.height p) = raise W₁.height p := fun p hp => by
    rw [key _ (Or.inl (show W.height ≤ raise W.height p 2 by rw [raise_apply_two]; linarith)),
      raise_raise, add_sub_cancel]
  refine Or.inl ⟨F, hF.stack_right W'.one_le_height u, ?_, ?_, ?_⟩
  · rintro φ ((hφ | ⟨i, hi, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · obtain ⟨φ', hφ', e⟩ := h1 φ hφ
      exact ⟨φ', Or.inl (Or.inl hφ'), e⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), hs i hi⟩
    · exact ⟨_, Or.inr (mem_image_of_mem _ hφ), fun b v hv =>
        (hW _ (W'.mem_slab φ hφ b v hv).1.le).symm⟩
  · rintro φ ((hφ | ⟨i, hi, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · obtain ⟨φ', hφ', e⟩ := h2 φ hφ
      exact ⟨φ', Or.inl (Or.inl hφ'), e⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), hs i hi⟩
    · exact ⟨_, Or.inr (mem_image_of_mem _ hφ), fun b v hv =>
        (hW _ (W'.mem_slab φ hφ b v hv).1.le).symm⟩
  · rw [trace_stack, trace_stack, Set.image_union, h3, ← image_comp]
    exact congrArg _ (image_congr fun p hp => (hW p hp.1.1.1.le).symm)

/-- Composites with isotopic second handlebodies are isotopic. -/
theorem IsIsotopic.stack_left (W : Handlebody s t) (h : W'.IsIsotopic W₁') :
    (W.stack W').IsIsotopic (W.stack W₁') := by
  obtain ⟨F, hF, h1, h2, h3⟩ | ⟨L, hL, rfl⟩ := h
  swap
  · exact isIsotopic_stack_left_of_isotopicB W W' hL
  have hlow : ∀ p : Space, p 2 ≤ W.height → raise W.height (F 1 (raise (-W.height) p)) = p :=
    fun p hp => by
      rw [hF.floor 1 _ (Or.inl (show raise (-W.height) p 2 ≤ 0 by rw [raise_apply_two]; linarith)),
        raise_raise, neg_add_cancel, raise_zero, id]
  have hup : ∀ p : Space, raise W.height (F 1 (raise (-W.height) (raise W.height p))) =
      raise W.height (F 1 p) := fun p => by rw [raise_raise, add_neg_cancel, raise_zero, id]
  have hs : ∀ i < t, ∀ b, EqOn (standardFoot i W.height b)
      ((fun p => raise W.height (F 1 (raise (-W.height) p))) ∘ standardFoot i W.height b)
      (closedBall 0 2) := fun i hi b v hv => by
    have e : standardFoot i W.height b v = raise W.height (standardFoot i 0 b v) :=
      (congrFun (congrFun ((raise_standardFoot W.height i 0).trans
        (congrArg (standardFoot i) (zero_add _))) b) v).symm
    rw [comp_apply, e, hup, hF.floor 1 _ (Or.inr ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩)]
  refine Or.inl ⟨_, hF.stack_left W.one_le_height s, ?_, ?_, ?_⟩
  · rintro φ ((hφ | ⟨i, hi, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact ⟨φ, Or.inl (Or.inl hφ), fun b v hv => (hlow _ (W.mem_slab φ hφ b v hv).2.le).symm⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), hs i hi⟩
    · obtain ⟨φ', hφ', e⟩ := h1 φ hφ
      exact ⟨_, Or.inr (mem_image_of_mem _ hφ'), fun b v hv =>
        (congrArg (raise W.height) (e b hv)).trans (hup _).symm⟩
  · rintro φ ((hφ | ⟨i, hi, rfl⟩) | ⟨φ, hφ, rfl⟩)
    · exact ⟨φ, Or.inl (Or.inl hφ), fun b v hv => (hlow _ (W.mem_slab φ hφ b v hv).2.le).symm⟩
    · exact ⟨_, Or.inl (Or.inr ⟨i, hi, rfl⟩), hs i hi⟩
    · obtain ⟨φ', hφ', e⟩ := h2 φ hφ
      exact ⟨_, Or.inr (mem_image_of_mem _ hφ'), fun b v hv =>
        (congrArg (raise W.height) (e b hv)).trans (hup _).symm⟩
  · rw [trace_stack, trace_stack, Set.image_union, h3, ← image_comp, ← image_comp]
    refine congrArg₂ _ ?_ (image_congr fun p _ => (hup p).symm)
    exact (image_id _).symm.trans (image_congr fun p hp => (hlow p hp.1.1.2.le).symm)

/-! ### Cancelling pairs -/

/-- An embedding of front boundaries carries a band that runs once through the tube of a handle to
such a band. -/
theorem RunsOnce.exists_image {R R' : Region} {g : Space → Space} (hg : R.IsEmbedding R' g)
    (hi : Injective g) {φ : AttachingMap} {k : ℝ × ℝ → R.Front} (h : RunsOnce R φ k)
    (hk : IsBandFamily (𝓡 3) fun _ : Fin 1 => k) : ∃ k' : ℝ × ℝ → R'.Front,
      IsBandFamily (𝓡 3) (fun _ : Fin 1 => k') ∧ RunsOnce R' (fun b v => g (φ b v)) k' ∧
      R'.trace (bandSet fun _ : Fin 1 => k') = g '' R.trace (bandSet fun _ : Fin 1 => k) := by
  obtain ⟨γ, hγ, h⟩ := h
  refine ⟨hg.map ∘ k, hk.comp_of_injOn hg.contMDiff_map hg.injective_map.injOn
    (fun x _ => hg.injective_mfderiv_map x) fun _ _ => BoundarylessManifold.isInteriorPoint,
    ⟨γ, hγ, fun s t hs ht v hv => ?_⟩, ?_⟩
  · rw [← h s t hs ht v hv, comp_apply, ← image_singleton, hg.trace_image, hi.mem_set_image]
  · rw [← hg.trace_image]
    exact congrArg _ (bandSet_comp hg.map _)

/-- A cancelling pair added to the first handlebody is one added to the composite. -/
theorem IsCancellingPair.stack_right (h : W.IsCancellingPair W₁) (W' : Handlebody t u) :
    (W.stack W').IsCancellingPair (W₁.stack W') := by
  obtain ⟨φ, hφ, hh, hW, hd, k, hk, hk1, hkd, hkt⟩ := h
  have hφ' : ∀ b, ∀ v ∈ closedBall (0 : Space) 2, φ b v 2 < W.height := fun b v hv =>
    ((W₁.mem_slab φ (hW.ge (mem_insert _ _)) b v hv).2).trans_eq hh
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  have hup : ∀ p ∈ raise W.height '' W'.trace, W.height < p 2 := by
    rintro _ ⟨p, hp, rfl⟩
    have : 0 < p 2 := hp.1.1.1
    rw [raise_apply_two]
    linarith
  obtain ⟨k', hk', hk1', e⟩ := hk1.exists_image (W₁.isEmbedding_id W'.toOneHandlebody)
    injective_id hk
  rw [image_id] at e
  refine ⟨φ, ?_, congrArg (· + W'.height) hh, ?_, ?_, k', hk', hk1', ?_, ?_⟩
  · rintro ((h | ⟨i, -, rfl⟩) | ⟨ψ, hψ, rfl⟩)
    · exact hφ h
    · have := hφ' false 0 h0
      simp [standardFoot_apply_two] at this
    · have h1 := hφ' false 0 h0
      have h2 : 0 < ψ false 0 2 := (W'.mem_slab ψ hψ false 0 h0).1
      rw [raise_apply_two] at h1
      linarith
  · show W₁.handles ∪ standardFeet t W₁.height ∪ raiseFeet W₁.height W'.handles = _
    rw [hW, hh, insert_union, insert_union]
    rfl
  · rw [trace_stack]
    refine hd.union_left (disjoint_left.2 fun p hp hp' => ?_)
    obtain ⟨φ, rfl, b, v, hv, rfl⟩ := hp'
    exact (hup _ hp).not_gt (hφ' b v hv)
  · refine Disjoint.mono_right e.le ?_
    rw [trace_stack]
    refine hkd.union_left (disjoint_left.2 fun p hp hp' => (hup p hp).not_gt ?_)
    exact (show p 2 < W₁.height from hp'.1.1.2).trans_eq hh
  · refine Eq.trans ?_ (congrArg _ e.symm)
    rw [trace_stack, trace_stack, hkt, hh, union_right_comm]

/-- A cancelling pair added to the second handlebody is one added to the composite. -/
theorem IsCancellingPair.stack_left (W : Handlebody s t) (h : W'.IsCancellingPair W₁') :
    (W.stack W').IsCancellingPair (W.stack W₁') := by
  obtain ⟨φ, hφ, hh, hW, hd, k, hk, hk1, hkd, hkt⟩ := h
  have hφ' : ∀ b, ∀ v ∈ closedBall (0 : Space) 2, W.height < raise W.height (φ b v) 2 :=
    fun b v hv => by
      have : 0 < φ b v 2 := (W₁'.mem_slab φ (hW.ge (mem_insert _ _)) b v hv).1
      rw [raise_apply_two]
      linarith
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  obtain ⟨k', hk', hk1', e⟩ := hk1.exists_image (W.isEmbedding_raise W₁'.toOneHandlebody)
    (injective_raise _) hk
  refine ⟨fun b v => raise W.height (φ b v), ?_, congrArg (W.height + ·) hh, ?_, ?_, k', hk', hk1',
    ?_, ?_⟩
  · rintro ((h | ⟨i, -, h⟩) | ⟨ψ, hψ, h⟩)
    · exact (hφ' false 0 h0).not_gt (W.mem_slab _ h false 0 h0).2
    · have h1 := hφ' false 0 h0
      have h2 : raise W.height (φ false 0) = _ := congrFun (congrFun h false) 0
      rw [h2] at h1
      simp [standardFoot_apply_two] at h1
    · refine hφ ?_
      rwa [← (show ψ = φ from funext fun b => funext fun v =>
        injective_raise W.height (congrFun (congrFun h b) v))]
  · show W.handles ∪ standardFeet t W.height ∪ raiseFeet W.height W₁'.handles = _
    rw [hW, raiseFeet, image_insert_eq, union_insert]
    rfl
  · rw [trace_stack]
    refine Disjoint.union_left (disjoint_left.2 fun p hp hp' => ?_) (disjoint_left.2 ?_)
    · obtain ⟨ψ, rfl, b, v, hv, rfl⟩ := hp'
      exact (hφ' b v hv).not_gt hp.1.1.2
    · rintro _ ⟨p, hp, rfl⟩ ⟨ψ, rfl, b, v, hv, e⟩
      exact disjoint_left.1 hd hp ⟨φ, rfl, b, v, hv, injective_raise _ e⟩
  · refine Disjoint.mono_right e.le ?_
    rw [trace_stack]
    refine Disjoint.union_left (disjoint_left.2 ?_)
      (disjoint_image_of_injective (injective_raise _) hkd)
    rintro _ hp ⟨p, hp', rfl⟩
    have h1 : raise W.height p 2 < W.height := hp.1.1.2
    have h2 : 0 < p 2 := hp'.1.1.1
    rw [raise_apply_two] at h1
    linarith
  · refine Eq.trans ?_ (congrArg _ e.symm)
    rw [trace_stack, trace_stack, hkt, Set.image_union, union_assoc]

/-! ### 2-equivalence -/

/-- Composites with 2-equivalent first handlebodies are 2-equivalent. -/
theorem TwoEquivalent.stack_right (h : W.TwoEquivalent W₁) (W' : Handlebody t u) :
    (W.stack W').TwoEquivalent (W₁.stack W') := by
  induction h with
  | rel W W₁ h =>
    exact .rel _ _ (h.imp (·.stack_right W') (Or.imp (·.stack_right W') (·.stack_right W')))
  | refl W => exact .refl _
  | symm W W₁ _ ih => exact ih.symm
  | trans W W₁ W₂ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Composites with 2-equivalent second handlebodies are 2-equivalent. -/
theorem TwoEquivalent.stack_left (W : Handlebody s t) (h : W'.TwoEquivalent W₁') :
    (W.stack W').TwoEquivalent (W.stack W₁') := by
  induction h with
  | rel W' W₁' h =>
    exact .rel _ _ (h.imp (·.stack_left W) (Or.imp (·.stack_left W) (·.stack_left W)))
  | refl W' => exact .refl _
  | symm W' W₁' _ ih => exact ih.symm
  | trans W' W₁' W₂' _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **Stacking respects 2-equivalence.** -/
theorem TwoEquivalent.stack (h : W.TwoEquivalent W₁) (h' : W'.TwoEquivalent W₁') :
    (W.stack W').TwoEquivalent (W₁.stack W₁') :=
  (h.stack_right W').trans _ _ _ (h'.stack_left W₁)

end Handlebody

end FurtherNotions.RelativeHandlebody

end
