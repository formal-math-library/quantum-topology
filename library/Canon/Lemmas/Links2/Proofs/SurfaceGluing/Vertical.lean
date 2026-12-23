/-
Vertical bands along a tangle with an inverse image.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ToBands
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.AtCuts
import Canon.Lemmas.Links2.Proofs.SurfaceGluing.CutBands
import Canon.Lemmas.Skein.NarrowTransverse
import Canon.Lemmas.Skein.Wall.Spectator

/-!
# Vertical bands along a tangle with an inverse image

Along a tangle of a cut surface which has an inverse image in the pieces there are bands which cross
the cuts vertically.

## Main results

* `Published2.Links.SurfaceGluing.exists_crossesCuts_thinBand`: thin bands of a germ cross the cuts
  when the core lines do.
* `Published2.Links.SurfaceGluing.exists_isCutBandsOf`: vertical bands along such a tangle.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open Published2.Links.StatedTangle
open scoped Manifold ContDiff Topology

namespace Published2.Links.SurfaceGluing

variable {S : MarkedSurface} {G : SurfaceGluing S}

/-- **Thin bands which cross the cuts.**  When the core lines of a germ of bands cross the cuts
vertically and transversally, at different heights over one cut, then so do thin bands. -/
theorem exists_crossesCuts_thinBand {n m : ℕ} {c : Fin n → ℝ × ℝ → S.punctured × ℝ}
    {a : Fin m → ℝ × ℝ → S.punctured × ℝ}
    (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) c a)
    (hcross : ∀ d k, ∀ t ∈ times k, (Sum.elim c a k (t, 0)).1 ∈ cut G d →
      IsVerticalCrossing (𝓡∂ 2) (cut G d) (Sum.elim c a k) (t, 0))
    (hheight : ∀ d k k', ∀ t ∈ times k, ∀ t' ∈ times k', (Sum.elim c a k (t, 0)).1 ∈ cut G d →
      (Sum.elim c a k' (t', 0)).1 ∈ cut G d →
      (Sum.elim c a k (t, 0)).2 = (Sum.elim c a k' (t', 0)).2 → SameTime k t k' t') :
    ∃ w, 0 < w ∧ CrossesCuts G (thinBand w c) (thinBand w a) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨w₀, hw₀, hp⟩ := hg.isTangleGermFamily_const.exists_pos_forall_isTangleParam_thinBand
  have h0 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ k : Fin n ⊕ Fin m, t ∈ times k := by
    rintro t ht (i | j)
    exacts [trivial, ht]
  have hper : ∀ i (k : ℤ) x s, c i (x + k, s) = c i (x, s) := fun i k x s =>
    apply_add_int_of_periodic (hg.closed.2.1 i) k x s
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) bandRect :=
    contMDiffOn_bandRect hg
  choose r hr hrA hrB using fun d => exists_width_of_core (I := 𝓡∂ 2) (b := Sum.elim c a)
    (isClosed_cut G d)
    (fun k => by
      rcases k with i | j
      exacts [(hg.closed.1 i).continuous.continuousOn, (hsm j).continuousOn])
    (fun k t ht hx => by
      rcases k with i | j
      · exact .inr (hg.closed.1 i)
      · have hn := mt (hg.mem_boundary_iff j t ht 0).2 fun hb => notMem_boundary_of_notMem_offCut
          (fun h => h d hx) (TangleStack.mem_boundary_prod_real_iff.1 hb)
        push Not at hn
        exact .inl (prod_mem_nhds (Icc_mem_nhds (ht.1.lt_of_ne' hn.1) (ht.2.lt_of_ne hn.2))
          (Icc_mem_nhds (by norm_num) (by norm_num))))
    (fun k => by
      rcases k with i | j
      exacts [(hg.closed.1 i).contMDiffOn, hsm j])
    (fun k t ht => hcross d k t (h0 ht k))
    (fun k k' t ht t' ht' hx hx' e s _ => by
      obtain ⟨rfl, l, rfl, hl⟩ := hheight d k k' t (h0 ht k) t' (h0 ht' k') hx hx' e
      rcases k with i | j
      · exact (hper i l t s).symm
      · simp [hl rfl])
  -- a common width
  obtain ⟨ε, hε, hεr⟩ := KRel.exists_pos_forall_le_of_finite fun d => (hr d).1
  obtain ⟨w, hw, hw₀', hwε, hw1⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ w₀ ∧ w ≤ ε ∧ w ≤ 1 :=
    ⟨min w₀ (min ε 1), lt_min hw₀ (lt_min hε one_pos), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hmem : ∀ d, ∀ q ∈ bandRect, ((q.1, w / r d * q.2) : ℝ × ℝ) ∈ bandRect := fun d q hq =>
    ⟨hq.1, by
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_pos (div_pos hw (hr d).1)]
      exact mul_le_one₀ ((div_le_one (hr d).1).2 (hwε.trans (hεr d))) (abs_nonneg _)
        (abs_le.2 hq.2)⟩
  have hmul : ∀ d (x : ℝ), r d * (w / r d * x) = w * x := fun d x => by
    rw [← mul_assoc, mul_div_cancel₀ _ (hr d).1.ne']
  have hfract : ∀ s t : ℝ, |t| ≤ 1 → ((Int.fract s, t) : ℝ × ℝ) ∈ bandRect := fun s t ht =>
    ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, abs_le.1 ht⟩
  have hfr : ∀ i s t, c i (Int.fract s, t) = c i (s, t) := fun i s t => by
    rw [← hper i ⌊s⌋ (Int.fract s), Int.fract_add_floor]
  have hpt : ∀ p ∈ bandSystemSet (thinBand w c) (thinBand w a),
      ∃ k, ∃ q ∈ bandRect, p = Sum.elim c a k (q.1, w * q.2) := by
    rintro p (⟨i, s, t, ht, rfl⟩ | hp)
    · exact ⟨.inl i, _, hfract s t ht, (thinBand_apply _ _ _ _ _).trans (hfr i s _).symm⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact ⟨.inr j, q, hq, thinBand_apply _ _ _ _ _⟩
  have hA : ∀ d k, ∀ q ∈ bandRect, (Sum.elim c a k (q.1, w * q.2)).1 ∈ cut G d →
      IsVerticalCrossing (𝓡∂ 2) (cut G d) (Sum.elim c a k) (q.1, w * q.2) := fun d k q hq hx => by
    have := hrA d k _ (hmem d q hq)
    simp only [hmul] at this
    exact this hx
  refine ⟨w, hw, hp 0 hz w hw hw₀', fun d i p hp hx => ?_, fun d j p hp hx => ?_,
    fun d p hp q hq hpd hqd e => ?_⟩
  · refine IsVerticalCrossing.thinBand hw hw1 (IsVerticalCrossing.of_periodic (k := -⌊p.1⌋)
      (hper i _) ?_)
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    refine hA d (.inl i) (Int.fract p.1, p.2) (hfract _ _ (abs_le.2 hp)) ?_
    rwa [show Sum.elim c a (.inl i) (Int.fract p.1, w * p.2) = thinBand w c i p from
      (hfr i _ _).trans (thinBand_apply _ _ _ _ _).symm]
  · exact IsVerticalCrossing.thinBand hw hw1 (hA d (.inr j) p hp
      (congrArg Prod.fst (thinBand_apply w a j p.1 p.2) ▸ hx))
  · obtain ⟨k, x, hx, rfl⟩ := hpt p hp
    obtain ⟨k', x', hx', rfl⟩ := hpt q hq
    have := hrB d k k' _ (hmem d x hx) _ (hmem d x' hx')
    simp only [hmul] at this
    exact this hpd hqd e

/-- **Vertical bands.**  Along a stated tangle which has an inverse image in the pieces there are
bands which cross the cuts. -/
theorem exists_isCutBandsOf {α : Canon.Skein.StatedTangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (G.piece k).punctured} (hβ : G.IsPreimage α.toTangle β) :
    ∃ T, IsCutBandsOf G α T := by
  obtain ⟨b, hb, hzero, hadm⟩ := exists_isAdmissible hβ
  have hα := α.isTangleBand
  have hT := α.toTangle.isTangle_strands
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hup : ∀ c, ∀ t ∈ times c, (α.strands c t).proj.1 ∈ G.offCutᶜ →
      ∃ k > (0 : ℝ), (α.strands c t).vector = (0, k) := fun c t ht hx => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (compl_offCut G ▸ hx)
    exact (hadm d).upright c t ht ((hzero d).symm ▸ hd)
  obtain ⟨C, A, hG, hC, hA, hCw, hAw, hCv, hAv⟩ := exists_isTangleGermFamily_vertical
    S.puncturedOrientation (Φ := fun i p => α.loop i p.2) (Ψ := fun j p => α.arc j p.2)
    (fun i => (hα.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (hα.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun _ => (isTallTangle_of_isTangleBand hα).isMarkedCurves) (fun _ => hα.heights_ne)
    (G.isOpen_offCut.isClosed_compl.preimage continuous_fst)
    (fun i _ t h => hup (.inl i) t trivial h) fun j _ t ht h => hup (.inr j) t ht h
  have hg := hG.isTangleGerm hz
  have hcore : ∀ c, ∀ t ∈ times c, Sum.elim (C 0) (A 0) c (t, 0) = (α.strands c t).proj := by
    rintro (i | j) t ht
    exacts [hC 0 i t, hA 0 j t ht]
  have hvert : ∀ c, ∀ t ∈ times c, (α.strands c t).proj.1 ∈ G.offCutᶜ → ∃ k > (0 : ℝ), ∀ s,
      Sum.elim (C 0) (A 0) c (t, s) =
        ((α.strands c t).proj.1, (α.strands c t).proj.2 + s * k) := by
    rintro (i | j) t ht h
    exacts [hCv 0 hz i t h, hAv 0 hz j t ht h]
  obtain ⟨w, hw, hc⟩ := exists_crossesCuts_thinBand (G := G) hg (fun d c t ht hx => by
    rw [hcore c t ht] at hx
    obtain ⟨k, hk, hs⟩ := hvert c t ht (compl_offCut G ▸ mem_iUnion.2 ⟨_, hx⟩)
    have hx' : (α.strands c t).proj.1 ∈ (b d).strip 0 0 := (hzero d).symm ▸ hx
    obtain ⟨U, hU, φ, hφ, hcU, e, he, hd⟩ := hzero d ▸
      isTransverseAtB_strands hT (hadm d).transverse ht hx'
    refine ⟨fun s _ => by rw [hs, hs], fun s _ s' _ hss => ?_, U, ?_, φ, hφ, hcU, e, he, ?_⟩
    · simp only [hs]
      linarith [mul_lt_mul_of_pos_right hss hk]
    · exact (congrArg (fun q : S.punctured × ℝ => U ∈ 𝓝 q.1) (hcore c t ht)).mpr hU
    · refine hd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_innerTimes c).mem_nhds (hT.mem_innerTimes ht
        ((b d).isInteriorPoint ((b d).strip_subset_range 0 0 hx')))] with u hu
      exact congrArg (fun q : S.punctured × ℝ => φ q.1) (hcore c u (innerTimes_subset_times c hu)))
    fun d c c' t ht t' ht' hx hx' e => by
      rw [hcore c t ht] at hx e
      rw [hcore c' t' ht'] at hx' e
      exact (hadm d).heights c c' t ht t' ht' ((hzero d).symm ▸ hx) ((hzero d).symm ▸ hx') e
  refine ⟨StatedTangle.ofParam hc.isTangleParam fun j b => α.state (j, b), _, _, hc, rfl,
    fun i t => ?_, fun j t ht => ?_⟩
  · refine follows_comp (r := 1) hw (f := mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (C 0 i) (t, 0))
      ⟨(hC 0 i t).symm, fun x y e => ?_⟩ ?_ fun v => ?_
    · obtain ⟨z, h, h'⟩ := hCw 0 hz i t
      exact pos_of_vol _ h h' e
    · rw [thinBand_apply, mul_zero, hC]
    · rw [one_mul]
      exact mfderiv_thinBand (hg.closed.1 i) w t v
  · refine follows_comp (r := 1) hw
      (f := mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (A 0 j) bandRect (t, 0))
      ⟨(hA 0 j t ht).symm, fun x y e => ?_⟩ ?_ fun v => ?_
    · obtain ⟨z, h, h'⟩ := hAw 0 hz j t ht
      exact pos_of_vol _ h h' e
    · rw [thinBand_apply, mul_zero, hA _ _ _ ht]
    · rw [one_mul]
      exact mfderivWithin_thinBand (hg.contMDiffOn j) w ht v

end Published2.Links.SurfaceGluing
