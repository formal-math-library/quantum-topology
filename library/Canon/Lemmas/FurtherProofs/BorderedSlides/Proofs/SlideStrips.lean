/-
The strips of a slide and the regions they meet.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Regions

/-!
# The strips of a slide

The slid circle bounds, with the circle slid over, a strip along that circle.  Off this strip every
region is still connected, and off the region of the bridge the new curves run in the strip.  So a
region before the slide and one after it are compared at a point off all strips; there is one near
every dart that survives the slide.

## Main results

* `FurtherProofs.BorderedSlides.isPreconnected_diff_overStrip`: off the strip a region is
  connected.
* `FurtherProofs.BorderedSlides.exists_mem_oldDart`,
  `FurtherProofs.BorderedSlides.exists_mem_topDart`: points near the darts, off the strips.
-/

open Set Filter Function Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Slide
open Canon.Floer.Heegaard.Nice (sgn sgn_true sgn_false)
open Canon (squeezeLine strictMono_squeezeLine squeezeLine_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k}
  {o : Canon.ManifoldOrientation (𝓡 2) S} (site : H.SlideSite o)

/-- The strip between the circle slid over and its parallel, with both. -/
def overStrip : Set S := site.map '' {q | q.2 ∈ Icc (5 / 2 : ℝ) 3}

theorem mem_domain_of_gt {x y : ℝ} (hy : 2 < y) : (x, y) ∈ bridgeDomain site.width :=
  .inr (.inl hy)

/-- Over the middle a region contains whole vertical segments up to the circle slid over. -/
theorem map_mem_regionSet {R : H.Region} {x y z : ℝ} (hy : y ∈ Ioo (2 : ℝ) 3)
    (hz : z ∈ Ioo (2 : ℝ) 3) (h : site.map (x, y) ∈ H.regionSet R) :
    site.map (x, z) ∈ H.regionSet R := by
  refine subset_regionSet_of_isPreconnected (T := (fun w => site.map (x, w)) '' Ioo 2 3)
    (isPreconnected_Ioo.image _ (site.continuousOn_map.comp (by fun_prop)
      fun w hw => mem_domain_of_gt site hw.1)) ?_ ⟨y, hy, rfl⟩ h ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩ (ha | hb)
  · refine regionSet_subset_complement _ h (.inl ((site.alpha_iff _ (mem_domain_of_gt site hy.1)).2
      (.inr ⟨hy.1, ?_⟩)))
    exact ((site.alpha_iff _ (mem_domain_of_gt site hw.1)).1 ha).elim
      (fun h' => absurd (show w < 1 from h'.1) (by linarith [hw.1])) And.right
  · rcases (site.beta_iff _ (mem_domain_of_gt site hw.1)).1 hb with h' | h' <;>
      linarith [hw.1, hw.2, show w = _ from h']

theorem map_mem_overStrip_iff {x y : ℝ} (hy : 2 < y) :
    site.map (x, y) ∈ overStrip site ↔ y ∈ Icc (5 / 2 : ℝ) 3 := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨q, hq, he⟩
  obtain ⟨h2, -⟩ := site.injective_mod q
    (mem_domain_of_gt site (by linarith [(show q.2 ∈ Icc (5 / 2 : ℝ) 3 from hq).1])) (x, y)
    (mem_domain_of_gt site hy) he
  exact (show q.2 = y from h2) ▸ hq

variable [T2Space S]

theorem isClosed_overStrip : IsClosed (overStrip site) := by
  have h : overStrip site = site.map '' (Icc (0 : ℝ) 1 ×ˢ Icc (5 / 2 : ℝ) 3) := by
    refine subset_antisymm ?_ (image_mono fun q hq => hq.2)
    rintro _ ⟨⟨x, y⟩, hq, rfl⟩
    refine ⟨(Int.fract x, y), ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, hq⟩, ?_⟩
    rw [← site.map_add_int (Int.fract x) y ⌊x⌋, Int.fract_add_floor]
  rw [h]
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (site.continuousOn_map.mono
    fun q hq => mem_domain_of_gt site (x := q.1) (by linarith [hq.2.1]))).isClosed

/-- **Off the strip along the circle slid over a region is still connected.** -/
theorem isPreconnected_diff_overStrip (F : H.CurveFrame o) (R : H.Region) :
    IsPreconnected (H.regionSet R \ overStrip site) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  set U := H.regionSet R \ overStrip site with hU
  have hUo : IsOpen U :=
    (isOpen_regionSet F.isOpen_complement R).sdiff (isClosed_overStrip site)
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  have hlow : ∀ {a s t : ℝ}, s ∈ Ioo (2 : ℝ) 3 → t ∈ Ioo (2 : ℝ) (5 / 2) →
      site.map (a, s) ∈ H.regionSet R → site.map (a, t) ∈ U := fun hs ht h =>
    ⟨map_mem_regionSet site hs ⟨ht.1, by linarith [ht.2]⟩ h,
      fun hT => absurd ((map_mem_overStrip_iff site ht.1).1 hT).1 (not_le.2 ht.2)⟩
  -- the points under the strip have the colour of the segment through them
  set V : Bool → Set S := fun b => (U ∩ f ⁻¹' {b}) ∪
    site.map '' {q | q.2 ∈ Ioo (2 : ℝ) 3 ∧ site.map (q.1, 9 / 4) ∈ U ∩ f ⁻¹' {b}} with hV
  have hVo : ∀ b, IsOpen (V b) := fun b => by
    have ho := hf.isOpen_inter_preimage hUo (isOpen_discrete {b})
    refine ho.union (site.isOpen_image ?_ fun q hq => mem_domain_of_gt site hq.1.1)
    exact (isOpen_Ioo.preimage continuous_snd).inter (ho.preimage
      (site.continuousOn_map.comp_continuous (by fun_prop) fun q =>
        mem_domain_of_gt site (by norm_num)))
  have huniq : ∀ w b b', w ∈ V b → w ∈ V b' → b = b' := by
    have key : ∀ b b' q, site.map q ∈ U ∩ f ⁻¹' {b} → q.2 ∈ Ioo (2 : ℝ) 3 →
        site.map (q.1, 9 / 4) ∈ U ∩ f ⁻¹' {b'} → b = b' := by
      rintro b b' ⟨a, s⟩ ⟨h1, h2⟩ hs ⟨-, h4⟩
      have hs' : s ∈ Ioo (2 : ℝ) (5 / 2) := ⟨hs.1, not_le.1 fun h =>
        h1.2 ((map_mem_overStrip_iff site hs.1).2 ⟨h, hs.2.le⟩)⟩
      refine Eq.trans (Eq.symm h2) (Eq.trans ?_ h4)
      exact (isPreconnected_Ioo.image (fun w => site.map (a, w)) (site.continuousOn_map.comp
        (by fun_prop) fun w hw => mem_domain_of_gt site hw.1)).constant (hf.mono (by
          rintro _ ⟨w, hw, rfl⟩
          exact hlow hs hw h1.1)) ⟨s, hs', rfl⟩ ⟨9 / 4, by norm_num, rfl⟩
    rintro w b b' (hw | ⟨q, hq, rfl⟩) (hw' | ⟨q', hq', he⟩)
    · exact (Eq.symm hw.2).trans hw'.2
    · subst he
      exact key b b' q' hw hq'.1 hq'.2
    · exact (key b' b q hw' hq.1 hq.2).symm
    · obtain ⟨-, n, hn⟩ := site.injective_mod q' (mem_domain_of_gt site hq'.1.1) q
        (mem_domain_of_gt site hq.1.1) he
      have h1 := hq.2.2
      rw [hn, site.map_add_int] at h1
      exact (Eq.symm h1).trans hq'.2.2
  have hcov : ∀ w ∈ H.regionSet R, ∃ b, w ∈ V b := by
    intro w hw
    by_cases hT : w ∈ overStrip site
    · obtain ⟨q, hq, rfl⟩ := hT
      have h3 : q.2 ≠ 3 := fun h => regionSet_subset_complement _ hw (.inr
        (mem_iUnion.2 ⟨site.over, by
          rw [show q = (q.1, 3) from Prod.ext rfl h]
          exact site.map_mem_beta_over⟩))
      have hq' : q.2 ∈ Ioo (2 : ℝ) 3 := ⟨by linarith [(show q.2 ∈ Icc (5 / 2 : ℝ) 3 from hq).1],
        (show q.2 ∈ Icc (5 / 2 : ℝ) 3 from hq).2.lt_of_ne h3⟩
      exact ⟨_, .inr ⟨q, ⟨hq', hlow hq' (by norm_num) hw, rfl⟩, rfl⟩⟩
    · exact ⟨_, .inl ⟨⟨hw, hT⟩, rfl⟩⟩
  by_contra hne
  have hpre : IsPreconnected (H.regionSet R) := by
    rw [regionSet_eq_connectedComponentIn hx.1]
    exact isPreconnected_connectedComponentIn
  obtain ⟨w, -, h1, h2⟩ := hpre (V (f x)) (V (f y)) (hVo _) (hVo _) (fun w hw => by
    obtain ⟨b, hb⟩ := hcov w hw
    by_cases hb' : b = f x
    · exact .inl (hb' ▸ hb)
    · exact .inr ((show b = f y by
        revert hb' hne
        cases b <;> cases f x <;> cases f y <;> simp) ▸ hb))
    ⟨x, hx.1, .inl ⟨hx, rfl⟩⟩ ⟨y, hy.1, .inl ⟨hy, rfl⟩⟩
  exact hne (huniq w _ _ h1 h2)

variable {site} {F : H.CurveFrame o} {t e : H.Dart}

/-- The bridge is in the region between the two edges at its ends. -/
theorem map_mem_of_column (hte : site.AreEnds F t e) {x y : ℝ} {n : ℤ} (hx : |x - n| < site.width)
    (hy : y ∈ Ioo (0 : ℝ) 3) : site.map (x, y) ∈ H.regionSet (dartRegion F.isTransverse t) := by
  have hsub : site.map '' (Ioo (-site.width) site.width ×ˢ Ioo 0 3) ⊆ H.complement := by
    rintro _ ⟨q, ⟨hX, hY⟩, rfl⟩ (ha | hb)
    · exact site.alpha_notMem_column (n := 0) (.inr (.inr ⟨0, by simpa [abs_lt] using hX⟩))
        (by simpa [abs_lt] using hX) ha
    · rcases (site.beta_iff q (.inr (.inr ⟨0, by simpa [abs_lt] using hX⟩))).1 hb with h | h <;>
        linarith [hY.1, hY.2]
  obtain ⟨w, ⟨hw, hw1⟩, (hw0 : 0 < w)⟩ := ((hte.onEdge_src.dartRegion.and
    (Ioo_mem_nhdsGT (one_pos (α := ℝ)))).and self_mem_nhdsWithin).exists
  rw [hte.band_src] at hw
  have h0 : (x - n, y) ∈ Ioo (-site.width) site.width ×ˢ Ioo (0 : ℝ) 3 := ⟨abs_lt.1 hx, hy⟩
  rw [← sub_add_cancel x n, site.map_add_int]
  refine subset_regionSet_of_isPreconnected ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (site.continuousOn_map.mono fun q hq => .inr (.inr ⟨0, by simpa [abs_lt] using hq.1⟩))) hsub
    ⟨(0, 0 + squeezeLine (1 / 2) (sgn true * w)), ⟨by simpa using site.width_pos, ?_⟩, rfl⟩ hw
    ⟨_, h0, rfl⟩
  have h1 := strictMono_squeezeLine (w := 1 / 2) (by norm_num)
    (show (0 : ℝ) < sgn true * w by simpa using hw0)
  have h2 := (abs_lt.1 (Canon.abs_squeezeLine_lt (w := 1 / 2) (by norm_num) (sgn true * w))).2
  rw [squeezeLine_zero] at h1
  constructor <;> linarith

omit [T2Space S] in
/-- Below the parallel a point off the bridges is off the strips. -/
theorem notMem_stripSet {x y : ℝ} (hx : ∀ n : ℤ, site.width / 2 ≤ |x - n|) (hy : y < 1 ∨ 2 < y)
    (hy' : y < 5 / 2) : site.map (x, y) ∉ site.stripSet := by
  have hq := site.mem_bridgeDomain_of_outside (x := x) hy
  rcases le_or_gt y 0 with h | h
  · rintro ⟨p, hp, he⟩
    obtain ⟨h2, -⟩ := site.injective_mod p
      (pantsInterior_subset site.width_pos site.width_le 0 hp) _ hq he
    exact (hp.1.1.trans_eq h2).not_ge h
  · exact site.notMem_stripSet_of_openHole hq (site.mem_openHole_of_forall hx h hy')

omit [T2Space S] in
/-- A point near one off the bridges is off their halves. -/
theorem half_width_le {a u : ℝ} (ha : ∀ n : ℤ, site.width ≤ |a - n|) (hu : |u| ≤ site.width / 2)
    (n : ℤ) : site.width / 2 ≤ |a + u - n| := by
  have h := abs_sub_abs_le_abs_sub (a - n : ℝ) (-u)
  rw [abs_neg, sub_neg_eq_add, sub_add_eq_add_sub] at h
  linarith [ha n]

/-- A dart off the side slid over has a point of its regions before and after the slide off the
strips. -/
theorem exists_mem_oldDart (hf : site.HasFootBands F) {x : H.Dart} (hx : ¬ site.IsBelow F x) :
    ∃ z, z ∈ site.slidSystem.regionSet
        (dartRegion (site.slidFrame F).isTransverse (site.oldDart F x)) ∧
      z ∈ H.regionSet (dartRegion F.isTransverse x) ∧ z ∉ site.stripSet := by
  by_cases hl : (F.sideOf false x).1 = site.src
  · obtain ⟨a, σ, v, ha, hd⟩ := site.exists_dartAt_foot hf (b := false) hl
    have hlim : Tendsto (fun u : ℝ => (a + sgn σ * u, sgn v * u)) (𝓝[>] 0) (𝓝 (a, (0 : ℝ))) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := ((hlim.eventually
      ((site.eventually_mem_regionSet_foot hf (b := false) hd).and
        (site.eventually_mem_regionSet_oldDart hf ha hd))).and
      (Ioo_mem_nhdsGT (half_pos site.width_pos))).exists
    have hpos : ∀ b : Bool, 0 < sgn b * (sgn b * u) := fun b => by
      rwa [← mul_assoc, Canon.Floer.Heegaard.Nice.sgn_mul_self, one_mul]
    have habs : ∀ b : Bool, |sgn b * u| = u := fun b => by cases b <;> simp [abs_of_pos hu0]
    have h1 : 0 < sgn σ * (a + sgn σ * u - a) := by rw [add_sub_cancel_left]; exact hpos σ
    have h2 := (le_abs_self (sgn v * u)).trans (habs v).le
    refine ⟨_, hu' h1 (hpos v), hu h1 (by simpa [SlideSite.footHeight] using hpos v),
      notMem_stripSet (half_width_le (site.width_le_of_mem_alpha (b := false)
        ((site.mem_times_foot hf false a).1 hd.mem_times)) ((habs σ).trans_le hu1.le)) (.inl ?_) ?_⟩
    all_goals linarith [site.width_le]
  · obtain ⟨l, a, σ, v, hd⟩ := F.exists_dartAt false x
    rw [hd.sideOf_eq] at hl
    have hout : ∀ u, ∀ᶠ w in 𝓝[>] (0 : ℝ), F.band false l (a + u, sgn v * w) ∉ site.stripSet := by
      intro u
      by_cases hlo : l = site.over
      · subst hlo
        obtain rfl : v = true :=
          (Bool.not_eq_false _).mp fun hv => hx (hd.sideOf_eq.trans (by rw [hv]))
        filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        rw [show F.band false site.over = site.levelBand (SlideSite.footHeight true) from hf true]
        rintro ⟨q, hq, he⟩
        have hs := strictMono_squeezeLine (w := 1 / 2) (by norm_num)
          (show (0 : ℝ) < sgn true * w by simpa using hw)
        rw [squeezeLine_zero] at hs
        obtain ⟨h', -⟩ := site.injective_mod q
          (pantsInterior_subset site.width_pos site.width_le 0 hq) _
          (site.levelBand_mem (c := SlideSite.footHeight true) (.inr (by
            norm_num [SlideSite.footHeight])) (a + u, sgn true * w)) he
        have h3 := hq.1.2
        simp only [SlideSite.footHeight, cond_true] at h'
        linarith
      · have hc : F.band false l (a + u, 0) ∉ site.pantsImage 0 := fun h =>
          (site.disjoint_pantsImage_beta (F.disjoint false) hl hlo).le_bot
            ⟨h, F.core_mem_circle false l _⟩
        have ht : Tendsto (fun w => F.band false l (a + u, sgn v * w)) (𝓝[>] 0)
            (𝓝 (F.band false l (a + u, 0))) :=
          (((F.continuous_band false l).comp (by fun_prop : Continuous fun w : ℝ =>
            (a + u, sgn v * w))).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
        exact (ht.eventually (site.isClosed_pantsImage.isOpen_compl.mem_nhds hc)).mono
          fun w hw h => hw (site.stripSet_subset_pantsImage h)
    obtain ⟨u, hu, hpos⟩ := (((CurveFrame.tendsto_sgn_mul σ).eventually
      (site.eventually_band_mem_regionSet_oldDart hl hd)).and
        (CurveFrame.eventually_sgn_mul_pos σ)).exists
    obtain ⟨w, hw, hw'⟩ := ((hu hpos).and (hout _)).exists
    exact ⟨_, hw.2, hw.1, hw'⟩

/-- A dart below the circle slid over and the one on the parallel under it have a common point of
their regions off the strips. -/
theorem exists_mem_topDart (hf : site.HasFootBands F) {x : H.Dart} (hx : site.IsBelow F x) :
    ∃ z, z ∈ site.slidSystem.regionSet (dartRegion (site.slidFrame F).isTransverse
        (site.topDart hf x hx.fst_eq)) ∧
      z ∈ H.regionSet (dartRegion F.isTransverse x) ∧ z ∉ site.stripSet := by
  obtain ⟨a, σ, ha, hd⟩ := site.exists_dartAt_over F hf hx
  have hl : ∀ c : ℝ, Tendsto (fun u : ℝ => (a + sgn σ * u, c - u)) (𝓝[>] 0) (𝓝 (a, c)) := fun c =>
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨u, ⟨hu, hu'⟩, hu0, hu1⟩ := ((((hl 3).eventually
    (site.eventually_mem_regionSet_foot hf (b := true) hd)).and ((hl (5 / 2)).eventually
      (site.eventually_mem_regionSet_topDart hf ha hd))).and
    (Ioo_mem_nhdsGT (half_pos site.width_pos))).exists
  have hw := site.width_le
  have habs : |sgn σ * u| = u := by cases σ <;> simp [abs_of_pos hu0]
  have h1 : 0 < sgn σ * (a + sgn σ * u - a) := by
    rwa [add_sub_cancel_left, ← mul_assoc, Canon.Floer.Heegaard.Nice.sgn_mul_self, one_mul]
  refine ⟨_, hu' h1 (by simpa using hu0), map_mem_regionSet site (y := 3 - u) ?_ ?_
      (hu h1 (by simpa [SlideSite.footHeight] using hu0)),
    notMem_stripSet (half_width_le (site.width_le_of_mem_alpha (b := true)
      ((site.mem_times_foot hf true a).1 hd.mem_times)) (habs.trans_le hu1.le)) (.inr ?_) ?_⟩
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith
  · linarith

/-- Off the region of the bridge the new curves are in the strip along the circle slid over. -/
theorem diff_overStrip_subset (hte : site.AreEnds F t e) {R : H.Region}
    (hR : R ≠ dartRegion F.isTransverse t) :
    H.regionSet R \ overStrip site ⊆ site.slidSystem.complement := by
  rintro z ⟨hz, hT⟩
  have hzc := regionSet_subset_complement _ hz
  refine site.mem_complement_slidSystem.2 ⟨fun h => hzc (.inl h), fun hL => ?_,
    fun l _ hl => hzc (.inr (mem_iUnion.2 ⟨l, hl⟩))⟩
  obtain ⟨q, hq, rfl⟩ := site.slidCircle_subset hL
  have hy : q.2 ∈ Icc (0 : ℝ) (5 / 2) := by
    obtain ⟨n, s, hs⟩ := (site.mem_slidCircle_iff hq).1 hL
    exact congrArg Prod.snd hs ▸ loopY_mem_Icc site.width s
  have h0 : q.2 ≠ 0 := fun h => hzc (.inr (mem_iUnion.2 ⟨site.src, by
    rw [show q = (q.1, 0) from Prod.ext rfl h]
    exact site.map_mem_beta_src⟩))
  by_cases hcol : ∃ n : ℤ, |q.1 - n| < site.width
  · obtain ⟨n, hn⟩ := hcol
    exact hR (eq_of_mem_regionSet hz
      (map_mem_of_column hte hn ⟨hy.1.lt_of_ne' h0, by linarith [hy.2]⟩))
  · push Not at hcol
    have h := ((site.mem_slidCircle_iff_of_forall hq fun n => by
      linarith [hcol n, site.width_pos]).1 hL).resolve_left h0
    exact hT ⟨q, ⟨h.ge, by linarith⟩, rfl⟩

end FurtherProofs.BorderedSlides
