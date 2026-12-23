/-
The regions after a slide over a circle that meets regions with base points.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Unbased

/-!
# The regions after a slide

A circle is slid at a site whose strips have no base points.  The edge that is slid has a region
without base points on the side of the slide and one with base points beyond it.  When the regions
without base points are discs before the slide, they are discs after it, and the combinatorial map
of the new curves is the slid map `slid`.

## Main definitions

* `FurtherProofs.BorderedSlides.basedMap`: the map of a frame, marked at the regions with base
  points.
* `FurtherProofs.BorderedSlides.IsBasedSlide`: the setting.
* `FurtherProofs.BorderedSlides.IsBasedSlide.slidIso`: the map after the slide.

## Main results

* `FurtherProofs.BorderedSlides.IsBasedSlide.disc_slid`: after the slide the regions without base
  points are discs.
-/

open Set Function Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Slide
open Canon.Floer.Heegaard.Nice (sgn_true sgn_false)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] CurveSystem.CurveFrame.toSquareMap slid

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} [T2Space S]

/-- The map of a frame, marked at the regions with points of a set. -/
@[implicit_reducible]
def basedMap (F : H.CurveFrame o) (P : Set S) : SquareMap :=
  { F.toSquareMap with
    marked := fun d => ¬ Disjoint (H.regionSet (dartRegion F.isTransverse d)) P
    marked_sA := fun d => by
      rw [show F.toSquareMap.sA d = F.edgeStep true d from rfl, CurveFrame.dartRegion_edgeStep]
    marked_sB := fun d => by
      rw [show F.toSquareMap.sB d = F.edgeStep false d from rfl, CurveFrame.dartRegion_edgeStep] }

variable {site : H.SlideSite o} {F : H.CurveFrame o} {t e : H.Dart} {P : Set S}

/-- The setting: a slide at a site whose strips have no base points, of an edge with a region
without base points on the side of the slide and one with base points beyond it.  The regions
without base points are discs. -/
structure IsBasedSlide (site : H.SlideSite o) (F : H.CurveFrame o) (t e : H.Dart) (P : Set S) :
    Prop where
  ends : site.AreEnds F t e
  canSlide_bare : (bare F.toSquareMap).CanSlide t e
  base_mem : P ⊆ H.complement
  disjoint : Disjoint (site.pantsImage 0) P
  free : Disjoint (H.regionSet (dartRegion F.isTransverse t)) P
  beyond : ¬ Disjoint (H.regionSet (dartRegion F.isTransverse (H.flipDart false t))) P
  disc : ∀ R : H.Region, Disjoint (H.regionSet R) P →
    Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : ℂ) 1)

namespace IsBasedSlide

variable (hs : IsBasedSlide site F t e P)
include hs

/-- The point across the gap is in the region beyond the edge. -/
theorem belowBridge_mem :
    site.belowBridge ∈ H.regionSet (dartRegion F.isTransverse (H.flipDart false t)) :=
  site.belowBridge_mem_regionSet hs.ends.hasFootBands (hs.ends.onEdge_betaEnd true true)

/-- **A region after the slide has a base point as soon as a region before it has one**, when they
share a point off the strips, and conversely. -/
theorem disjoint_iff {R' : site.slidSystem.Region} {R : H.Region} {z : S}
    (hz : z ∈ site.slidSystem.regionSet R') (hzR : z ∈ H.regionSet R) (hzs : z ∉ site.stripSet) :
    Disjoint (site.slidSystem.regionSet R') P ↔ Disjoint (H.regionSet R) P := by
  have hsrc : ∀ {y}, y ∈ H.complement → y ∉ H.beta site.src := fun hy h =>
    hy (.inr (mem_iUnion.2 ⟨_, h⟩))
  have hzH := regionSet_subset_complement _ hzR
  rw [← not_iff_not, not_disjoint_iff, not_disjoint_iff]
  constructor
  · rintro ⟨p, hpR, hp⟩
    by_cases hB : site.belowBridge ∈ site.slidSystem.regionSet R'
    · rcases site.regionSet_subset_of_belowBridge_mem F hB hs.belowBridge_mem hz with (h | h) | h
      · exact eq_of_mem_regionSet h hzR ▸ not_disjoint_iff.1 hs.beyond
      exacts [absurd h hzs, absurd h (hsrc hzH)]
    · exact ⟨p, (site.regionSet_subset_of_belowBridge_notMem hB hz hzR).1 hpR, hp⟩
  · rintro ⟨p, hpR, hp⟩
    have hsub : overStrip site ⊆ site.pantsImage 0 := image_mono fun q hq =>
      ⟨⟨by linarith [(show q.2 ∈ Icc (5 / 2 : ℝ) 3 from hq).1], hq.2⟩, fun h => by
        linarith [(show q.2 ∈ Icc (5 / 2 : ℝ) 3 from hq).1, h.2,
          (loopHigh_mem_Icc site.width_pos q.1).2]⟩
    refine ⟨p, subset_regionSet_of_isPreconnected (isPreconnected_diff_overStrip site F R)
      (diff_overStrip_subset hs.ends ?_) ⟨hzR, fun h => ?_⟩ hz
      ⟨hpR, fun h => Set.disjoint_left.1 hs.disjoint (hsub h) hp⟩, hp⟩
    · rintro rfl
      exact Set.disjoint_left.1 hs.free hpR hp
    · rcases site.mem_stripSet_or_src (regionSet_subset_complement _ hz) (hsub h) with h' | h'
      exacts [hzs h', hsrc hzH h']

omit hs in
/-- A region after the slide within the strips, off the region of the bridge, is a disc. -/
theorem disc_of_subset_stripSet (hte : site.AreEnds F t e) {R' : site.slidSystem.Region}
    {R : H.Region} {z : S} (hz : z ∈ site.slidSystem.regionSet R')
    (hsub : site.slidSystem.regionSet R' ⊆ H.regionSet R) (hR : R ≠ dartRegion F.isTransverse t)
    (hzs : z ∈ site.stripSet) :
    Nonempty (site.slidSystem.regionSet R' ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨⟨x, y⟩, hq, rfl⟩ := hzs
  have hcol : ∀ x' y', y' ∈ Ioo (0 : ℝ) 3 → site.map (x', y') ∈ site.slidSystem.regionSet R' →
      ∀ n : ℤ, site.width ≤ |x' - n| := fun x' y' hy h n => by
    by_contra! hn
    exact hR (eq_of_mem_regionSet (hsub h) (map_mem_of_column hte hn hy))
  have hx := hcol x y hq.1 hz
  have hy2 : 2 < y := (site.column_or_high_of_mem_pantsInterior hq).resolve_left fun ⟨n, hn⟩ =>
    (hx n).not_gt hn
  have hdom : ∀ {u w : ℝ}, 2 < w → (u, w) ∈ bridgeDomain site.width := mem_domain_of_gt site
  have hline : ∀ u : ℝ, (∀ n : ℤ, site.width ≤ |u - n|) → site.map (u, 5 / 2) ∈ site.slidCircle :=
    fun u hu => (site.mem_slidCircle_iff_of_forall (hdom (by norm_num)) fun n => by
      linarith [hu n, site.width_pos]).2 (.inr rfl)
  obtain ⟨hzα, hzL, -⟩ := site.mem_complement_slidSystem.1 (regionSet_subset_complement _ hz)
  have hy : 5 / 2 < y := by
    by_contra! h
    rcases h.lt_or_eq with h | rfl
    · exact hq.2 ((mem_closedHole_iff site.width_pos site.width_le).2 (.inl
        (site.mem_openHole_of_forall (fun n => by linarith [hx n, site.width_pos]) hq.1.1 h)))
    · exact hzL (hline x hx)
  -- the edge over the point
  have hα : ∀ u, u ∈ F.times false site.over ↔ site.map (u, 3) ∈ H.alphaUnion := fun u =>
    site.mem_times_foot hte.hasFootBands true u
  have hne : (F.times false site.over).Nonempty := by
    obtain ⟨-, s, σ, -, -, h⟩ := hte.onEdge_over
    exact ⟨s, h.mem_times⟩
  obtain ⟨a, ha, hax, hfa⟩ := F.exists_next hne x false
  obtain ⟨b, hb, hbx, hfb⟩ := F.exists_next hne x true
  simp only [sgn_false, sgn_true, one_mul, neg_mul, neg_sub, sub_pos] at hax hbx hfa hfb
  have hfree : ∀ u ∈ Ioo a b, u ∉ F.times false site.over := fun u hu h => by
    rcases lt_trichotomy u x with h' | rfl | h'
    exacts [hfa u h' hu.1 h, hzα ((site.alpha_iff _ (hdom hy2)).2 (.inr ⟨hy2, (hα _).1 h⟩)),
      hfb u h' hu.2 h]
  have hab : b ≤ a + 1 := by
    by_contra! h
    exact hfree (a + 1) ⟨by linarith, h⟩ (by simpa using (F.times_add_int 1).2 ha)
  set Q := Ioo a b ×ˢ Ioo (5 / 2 : ℝ) 3 with hQ
  have hQc : ContinuousOn site.map Q :=
    site.continuousOn_map.mono fun q hq => hdom (by linarith [hq.2.1])
  have hQR : site.map '' Q ⊆ site.slidSystem.regionSet R' := by
    refine subset_regionSet_of_isPreconnected ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      hQc) ?_ ⟨_, ⟨⟨hax, hbx⟩, hy, hq.1.2⟩, rfl⟩ hz
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw2 : 2 < w := by linarith [hw.1]
    refine site.mem_complement_slidSystem.2 ⟨fun h => hfree u hu ((hα u).2 ?_), fun h => ?_,
      fun l _ h => ?_⟩
    · exact (((site.alpha_iff _ (hdom hw2)).1 h).resolve_left fun h' => by
        linarith [show w < 1 from h'.1]).2
    · obtain ⟨n, s, hs⟩ := (site.mem_slidCircle_iff (hdom hw2)).1 h
      linarith [(loopY_mem_Icc site.width s).2, hw.1,
        show loopY site.width s = w from congrArg Prod.snd hs]
    · rcases (site.beta_iff _ (hdom hw2)).1 (mem_iUnion.2 ⟨l, h⟩) with h' | h' <;>
        linarith [hw.2, show w = _ from h']
  have hRQ : site.slidSystem.regionSet R' ⊆ site.map '' Q := by
    have hpre : IsPreconnected (site.slidSystem.regionSet R') := by
      rw [regionSet_eq_connectedComponentIn hz]
      exact isPreconnected_connectedComponentIn
    refine hpre.subset_left_of_subset_union (v := (site.map '' (Icc a b ×ˢ Icc (5 / 2 : ℝ) 3))ᶜ)
      (site.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq => hdom (by linarith [hq.2.1]))
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (site.continuousOn_map.mono
        fun q hq => hdom (by linarith [hq.2.1]))).isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (image_mono (prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self))) (fun w hw => ?_) ⟨_, hz, _, ⟨⟨hax, hbx⟩, hy, hq.1.2⟩, rfl⟩
    refine (em (w ∈ site.map '' (Icc a b ×ˢ Icc (5 / 2 : ℝ) 3))).imp ?_ id
    rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨hwα, hwL, hwβ⟩ := site.mem_complement_slidSystem.1 (regionSet_subset_complement _ hw)
    have hv2 : 2 < v := by linarith [hv.1]
    have hne' : u ∉ F.times false site.over := fun h =>
      hwα ((site.alpha_iff _ (hdom hv2)).2 (.inr ⟨hv2, (hα u).1 h⟩))
    have hu' : u ∈ Ioo a b := ⟨hu.1.lt_of_ne (by rintro rfl; exact hne' ha),
      hu.2.lt_of_ne (by rintro rfl; exact hne' hb)⟩
    refine ⟨_, ⟨hu', hv.1.lt_of_ne ?_, hv.2.lt_of_ne ?_⟩, rfl⟩
    · rintro rfl
      exact hwL (hline u (hcol u (11 / 4) (by norm_num)
        (hQR ⟨(u, 11 / 4), ⟨hu', by norm_num⟩, rfl⟩)))
    · rintro rfl
      exact hwβ site.over site.src_ne_over.symm site.map_mem_beta_over
  rw [subset_antisymm hRQ hQR]
  let : ChartedSpace ℂ (EuclideanSpace ℝ (Fin 2)) :=
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
      |>.singletonChartedSpace rfl
  let : ChartedSpace ℂ S := ChartedSpace.comp ℂ (EuclideanSpace ℝ (Fin 2)) S
  refine (BorderedFloer.Gluing.nonempty_homeomorph_rectangle (hax.trans hbx) (by norm_num) hQc
    fun p hp q hq he => ?_).2
  obtain ⟨h2, n, hn⟩ := site.injective_mod p (hdom (by linarith [hp.2.1])) q
    (hdom (by linarith [hq.2.1])) he
  obtain ⟨h3, h4⟩ := hp.1
  obtain ⟨h5, h6⟩ := hq.1
  have h7 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
  obtain rfl : n = 0 := by
    have h8 : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h7.1, by exact_mod_cast h7.2⟩
    omega
  exact Prod.ext (by simpa using hn.symm) h2

/-- **After the slide a region without base points is a disc.** -/
theorem disc_slid {R' : site.slidSystem.Region} (hR' : Disjoint (site.slidSystem.regionSet R') P) :
    Nonempty (site.slidSystem.regionSet R' ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have hlc := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨⟨z, hzc⟩, hzR'⟩ := ConnectedComponents.surjective_coe R'
  have hz : z ∈ site.slidSystem.regionSet R' := mem_regionSet.2 ⟨hzc, hzR'⟩
  have hB : site.belowBridge ∉ site.slidSystem.regionSet R' := fun hB => by
    refine hs.beyond ((hs.disjoint_iff hB hs.belowBridge_mem ?_).1 hR')
    rintro ⟨q, hq, he⟩
    obtain ⟨h2, -⟩ := site.injective_mod q
      (pantsInterior_subset site.width_pos site.width_le 0 hq) (0, -(1 / 4)) (.inl (by norm_num)) he
    have := hq.1.1
    norm_num [h2] at this
  have hB' : site.belowBridge ∉ connectedComponentIn site.slidSystem.complement z :=
    regionSet_eq_connectedComponentIn hz ▸ hB
  obtain ⟨hzH, he⟩ := Sutured.Nice.slidComponent_eq hzc hB'
  obtain ⟨R, hzR, hR⟩ := Sutured.Nice.exists_regionSet_eq hzH
  by_cases hP : Disjoint (H.regionSet R) P
  · rw [regionSet_eq_connectedComponentIn hz, he]
    exact Sutured.Nice.nonempty_homeomorph_ball_of_cut (hR ▸ hs.disc R hP)
      (F.isOpen_complement.connectedComponentIn.sdiff site.slidCurve.isCompact_range.isClosed)
      (fun g hg => Sutured.Nice.exists_arc_out F z hg)
      ⟨mem_connectedComponentIn hzH, (site.mem_complement_slidSystem.1 hzc).2.1⟩
  · refine disc_of_subset_stripSet hs.ends hz
      (site.regionSet_subset_of_belowBridge_notMem hB hz hzR).1 ?_ ?_
    · rintro rfl
      exact hP hs.free
    · by_contra hzs
      exact hP ((hs.disjoint_iff hz hzR hzs).1 hR')

/-- After the slide a region has base points exactly when its darts are marked. -/
theorem slidMarked_iff (X : F.toSquareMap.SlideDart t e) :
    ¬ Disjoint (site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse
        (site.slideEquiv hs.ends X))) P ↔ slidMarked (M := basedMap F P) t e X := by
  have hf := hs.ends.hasFootBands
  -- the darts below the circle slid over
  have hbelow : ∀ x ∈ F.toSquareMap.side e, (¬ Disjoint (site.slidSystem.regionSet
      (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x))) P ↔
        x = e ∨ x = F.edgeStep false e) := by
    intro x hx
    by_cases hend : x = e ∨ x = F.edgeStep false e
    · refine iff_of_true (fun hd => hs.beyond ?_) hend
      have hband := sameFace_band hs.ends hs.canSlide_bare
      have hface : (site.slidFrame F).SameFace (site.oldDart F x)
          (site.oldDart F (H.flipDart false t)) := by
        rcases hend with rfl | rfl
        exacts [hband.1, hband.2]
      rw [hface.dartRegion_eq] at hd
      obtain ⟨z, hz, hz', hzs⟩ := exists_mem_oldDart hf (x := H.flipDart false t) fun h =>
        hs.canSlide_bare.notMem_side (true, true) ((SlideSite.mem_side_iff hs.ends).2 h)
      exact (hs.disjoint_iff hz hz' hzs).1 hd
    · rw [not_or] at hend
      refine iff_of_false (not_not.2 (hs.disjoint.mono_left ?_)) (not_or.2 hend)
      exact (SlideSite.regionSet_strip hs.ends ((SlideSite.mem_side_iff hs.ends).1 hx)
        hend.1 hend.2).1.trans site.stripSet_subset_pantsImage
  have hband : ∀ x, x ∈ F.toSquareMap.side e → ((x = e ∨ x = F.edgeStep false e) ↔
      (x = e ∨ x = F.edgeStep false e) ∧ (basedMap F P).marked ((basedMap F P).fB t)) := fun x _ =>
    (and_iff_left hs.beyond).symm
  rcases X with x | ⟨⟨x, hx⟩, _ | _⟩
  · by_cases hx : x ∈ F.toSquareMap.side e
    · refine (hbelow x hx).trans ((hband x hx).trans (or_iff_right fun h => h.1 hx).symm)
    · obtain ⟨z, hz, hz', hzs⟩ := exists_mem_oldDart hf (x := x) fun h =>
        hx ((SlideSite.mem_side_iff hs.ends).2 h)
      refine (not_congr (hs.disjoint_iff hz hz' hzs)).trans ⟨fun h => .inl ⟨hx, h⟩, ?_⟩
      rintro (h | ⟨rfl | rfl, -⟩)
      exacts [h.2, absurd (SquareMap.self_mem_side _) hx,
        absurd ((SquareMap.sB_mem_side (M := F.toSquareMap) _).2 (SquareMap.self_mem_side _)) hx]
  · obtain ⟨z, hz, hz', hzs⟩ := exists_mem_topDart hf ((SlideSite.mem_side_iff hs.ends).1 hx)
    exact not_congr (hs.disjoint_iff hz hz' hzs)
  · have h1 := CurveFrame.sameFace_edgeStep (F := site.slidFrame F) true (site.oldDart F x)
    rw [site.edgeStep_true_oldDart_of_isBelow hf ((SlideSite.mem_side_iff hs.ends).1 hx)] at h1
    have := (hbelow x hx).trans (hband x hx)
    rwa [h1.dartRegion_eq] at this

/-- **The map after the slide** is the slid map. -/
def slidIso : (slid (M := basedMap F P) hs.canSlide_bare).Iso (basedMap (site.slidFrame F) P) where
  toEquiv := site.slideEquiv hs.ends
  map_sA := slideEquiv_sA hs.ends hs.canSlide_bare
  map_sB := slideEquiv_sB hs.ends hs.canSlide_bare
  map_fA := slideEquiv_fA hs.ends hs.canSlide_bare
  map_fB := slideEquiv_fB hs.ends hs.canSlide_bare
  map_marked := hs.slidMarked_iff

/-- The old darts stay at their crossings. -/
theorem slidIso_old (x : H.Dart) : ((hs.slidIso.toEquiv (.inl x)).1 : S) = x.1 := by
  obtain ⟨i, t, σ, v, hx⟩ := F.exists_dartAt true x
  exact (site.oldDart_dartAt_true hx).1.trans hx.1.symm

end IsBasedSlide

end FurtherProofs.BorderedSlides
