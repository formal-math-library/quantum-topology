/-
Sites of slides near two circles and a region between them.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Site
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Replace
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SiteIsos
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidRegions

/-!
# Thin sites

A slide of the map of a system of curves has a site whose two ends lie in a given neighbourhood of
the two circles and whose bridge lies in the region between the two edges.

## Main results

* `FurtherProofs.BorderedSlides.exists_thin_site`: the site.
* `FurtherProofs.BorderedSlides.IsTipSite.exists_thin_site`: the site inside the tip of a finger.
-/

open Set Function
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Slide Sutured.Nice
open Canon (abs_squeezeLine_lt squeezeLine_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- Two sites with the same two circles have the same ends. -/
theorem exists_areEnds {site site' : H.SlideSite o} (hsrc : site'.src = site.src)
    (hover : site'.over = site.over)
    (hmap : ∀ x, site'.map (x, 0) = site.map (x, 0) ∧ site'.map (x, 3) = site.map (x, 3))
    {F : H.CurveFrame o} {t e : H.Dart} (hte : site.AreEnds F t e) :
    ∃ G : H.CurveFrame o, site'.AreEnds G t e := by
  classical
  let band : Bool → Fin m → ℝ × ℝ → S
    | true, l => F.band true l
    | false, l => if l = site'.src then site'.levelBand 0 else if l = site'.over then
        site'.levelBand 3 else F.band false l
  have hcore : ∀ l x, band false l (x, 0) = F.core false l x := fun l x => by
    simp only [band]
    split_ifs with ha hb
    · rw [ha, hsrc, CurveFrame.core, hte.band_src, site'.levelBand_zero, site.levelBand_zero]
      exact (hmap x).1
    · rw [hb, hover, CurveFrame.core, hte.band_over, site'.levelBand_zero, site.levelBand_zero]
      exact (hmap x).2
    · rfl
  let G : H.CurveFrame o :=
    { isTransverse := F.isTransverse
      band := band
      isOrientedBand := fun a l => by
        cases a
        · simp only [band]
          split_ifs
          exacts [site'.isOrientedBand_levelBand (Or.inl (by norm_num)),
            site'.isOrientedBand_levelBand (Or.inr (by norm_num)), F.isOrientedBand false l]
        · exact F.isOrientedBand true l
      range_core := fun a l => by
        cases a
        · exact (congrArg range (funext (hcore l))).trans (F.range_core false l)
        · exact F.range_core true l
      disjoint := F.disjoint }
  have hchange : ∀ l, F.IsTimeChange G false l id true := fun l =>
    { continuous := continuous_id
      strictMono := fun x y h => by simpa using h
      surjective := surjective_id
      core_eq := fun x => hcore l x }
  exact ⟨G,
    { band_src := by simp [G, band]
      band_over := by simp [G, band, site'.src_ne_over.symm]
      onEdge_src := by
        rw [hsrc]
        simpa using (hchange site.src).onEdge hte.onEdge_src
      onEdge_over := by
        rw [hover]
        simpa using (hchange site.over).onEdge hte.onEdge_over
      mod_two_src := hte.mod_two_src
      mod_two_over := hte.mod_two_over }⟩

variable [T2Space S] {F : H.CurveFrame o}

/-- **A thin site.**  A slide of the map is, up to isomorphism, named by the ends of a site whose
bridge lies in the region between the two edges and whose ends lie in an open set that holds the two
circles, when the set and the region have no base points. -/
theorem exists_thin_site {t e : H.Dart} (h : (bare F.toSquareMap).CanSlide t e) {O : Set S}
    (hO : IsOpen O) (hb : ∀ l, H.base l ∉ O ∪ H.regionSet (dartRegion F.isTransverse t))
    (ht : H.beta (F.sideOf false t).1 ⊆ O) (he : H.beta (F.sideOf false e).1 ⊆ O) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart),
      (t' = t ∧ e' = e ∨ t' = F.edgeStep false t ∧ e' = F.edgeStep false e) ∧
        (F.sideOf false t).1 = site.src ∧ (F.sideOf false e).1 = site.over ∧
        site.AreEnds G t' e' ∧
        (∀ q ∈ bridgeDomain site.width, q.2 ≤ 1 ∨ 2 ≤ q.2 → site.map q ∈ O) ∧
        ∀ x y : ℝ, |x| < site.width → 0 < y → y < 3 →
          site.map (x, y) ∈ H.regionSet (dartRegion F.isTransverse t) := by
  have hR : ∀ {x y}, (bare F.toSquareMap).SameFace x y →
      dartRegion F.isTransverse x = dartRegion F.isTransverse y := fun hxy => by
    induction hxy with
    | refl => rfl
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      exacts [ih.trans (CurveFrame.dartRegion_edgeStep true _).symm,
        ih.trans (CurveFrame.dartRegion_edgeStep false _).symm]
  obtain ⟨site, G, t', e', hte, hs, ho, hends⟩ :=
    exists_site (F := unbasedFrame F) (fun l => l.elim0) (canSlide_unbased h) (hR h.sameFace)
  obtain ⟨η, h0, h1, hη⟩ := exists_narrow_height site hO (hs ▸ ht) (ho ▸ he)
  have hmap : ∀ x, (narrowSite site h0 h1).map (x, 0) = site.map (x, 0) ∧
      (narrowSite site h0 h1).map (x, 3) = site.map (x, 3) := fun x => by
    constructor
    · show site.map (x, narrowHeight η 0) = _
      rw [narrowHeight_of_le zero_le_one, squeezeLine_zero]
    · show site.map (x, narrowHeight η 3) = _
      rw [narrowHeight_of_ge (by norm_num), sub_self, squeezeLine_zero, add_zero]
  obtain ⟨G', hG'⟩ :=
    exists_areEnds (site := site) (site' := narrowSite site h0 h1) rfl rfl hmap hends
  have hmem : ∀ q ∈ bridgeDomain site.width, q.2 ≤ 1 ∨ 2 ≤ q.2 →
      (narrowSite site h0 h1).map q ∈ O := fun q _ h12 => by
    show site.map (q.1, narrowHeight η q.2) ∈ O
    rcases h12 with hy | hy
    · rw [narrowHeight_of_le hy]
      exact (hη q.1 _ (abs_squeezeLine_lt h0 q.2)).1
    · rw [narrowHeight_of_ge hy]
      exact (hη q.1 _ (abs_squeezeLine_lt h0 (q.2 - 3))).2
  have hRt : dartRegion F.isTransverse t' = dartRegion F.isTransverse t := by
    rcases hte with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [rfl, CurveFrame.dartRegion_edgeStep (F := F) false t]
  have hcol : ∀ {q : ℝ × ℝ} {n : ℤ}, |q.1 - n| < site.width → q.2 ∈ Ioo 0 3 →
      (narrowSite site h0 h1).map q ∈ H.regionSet (dartRegion F.isTransverse t) := fun hn hy =>
    hRt ▸ map_mem_of_column hG' hn hy
  refine ⟨{ narrowSite site h0 h1 with
      base_notMem := fun l ⟨q, hq, he⟩ => hb l ?_ },
    ⟨G'.isTransverse, G'.band, G'.isOrientedBand, G'.range_core, G'.disjoint⟩, t', e', hte, hs, ho,
    ⟨hG'.1, hG'.2, hG'.3, hG'.4, hG'.5, hG'.6⟩, hmem, fun x y hx hy0 hy3 =>
      hcol (n := 0) (by rwa [Int.cast_zero, sub_zero]) ⟨hy0, hy3⟩⟩
  rw [← he]
  by_cases h12 : q.2 ≤ 1 ∨ 2 ≤ q.2
  · exact .inl (hmem q hq h12)
  · rw [not_or, not_le, not_le] at h12
    rcases hq with h | h | ⟨n, hn⟩
    exacts [absurd h h12.1.not_gt, absurd h h12.2.not_gt,
      .inr (hcol hn ⟨by linarith [h12.1], by linarith [h12.2]⟩)]

/-- **The site of a slide inside the tip of a finger.** -/
theorem IsTipSite.exists_thin_site {ι κ : Type} {C : Curves F.toSquareMap ι κ} {t e : H.Dart}
    (hs : IsTipSite C t e) (hw : range H.base ⊆ H.complement)
    (hdisc : ∀ R : H.Region, Disjoint (H.regionSet R) (range H.base) →
      Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : ℂ) 1)) {O : Set S} (hO : IsOpen O)
    (hb : Disjoint O (range H.base)) (ht : H.beta (F.sideOf false t).1 ⊆ O)
    (he : H.beta (F.sideOf false e).1 ⊆ O) :
    ∃ (site : H.SlideSite o) (G : H.CurveFrame o) (t' e' : H.Dart),
      IsBasedSlide site G t' e' (range H.base) ∧
        (∀ C' : Curves G.toSquareMap ι κ, KeepsCurves (CurveFrame.changeIso F G) C C' →
          IsTipSite C' t' e') ∧
        dartSign (M := G.toSquareMap) e' = -1 ∧
        (F.sideOf false t).1 = site.src ∧ (F.sideOf false e).1 = site.over ∧
        (∀ q ∈ bridgeDomain site.width, q.2 ≤ 1 ∨ 2 ≤ q.2 → site.map q ∈ O) ∧
        ∀ x y : ℝ, |x| < site.width → 0 < y → y < 3 →
          site.map (x, y) ∈ H.regionSet (dartRegion F.isTransverse t) := by
  have key : ∀ {T : Set S}, Disjoint T (range H.base) ↔ ∀ l, H.base l ∉ T := by
    simp [Set.disjoint_right]
  have hfree : ∀ l, H.base l ∉ H.regionSet (dartRegion F.isTransverse t) := fun l hl =>
    hs.not_marked ⟨l, hl⟩
  obtain ⟨site, G, t', e', hte, hsrc, hover, hends, hO', hcol⟩ :=
    BorderedSlides.exists_thin_site hs.canSlide hO (fun l h => h.elim (key.1 hb l) (hfree l)) ht he
  have hs' : IsTipSite C t' e' := by
    rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hs, hs.symm]
  have hG := (keepsCurves_map (φ := CurveFrame.changeIso F G) (fun _ => rfl) C).isTipSite hs'
  refine ⟨site, G, t', e', ⟨hends, hG.canSlide, hw, key.2 site.base_notMem_pantsImage,
    key.2 fun l hl => hG.not_marked ⟨l, hl⟩, fun hd => ?_, hdisc⟩, fun C' hC' => hC'.isTipSite hs',
    ?_, hsrc, hover, hO', hcol⟩
  · obtain ⟨l, hl⟩ := hG.marked_beyond
    exact key.1 hd l hl
  · exact if_pos (decide_eq_true hends.mod_two_over)

end FurtherProofs.BorderedSlides
