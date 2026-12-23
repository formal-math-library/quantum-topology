/-
The index of the small bigon of a finger.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingBigon

/-!
# The index of the small bigon

The small bigon is a region with two corners, so its Euler measure is one half, and each of its two
corners contributes one quarter to the index.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.embeddedIndex_bigonDomain`: the index is one.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerTheory.BorderedPairing

noncomputable section

namespace BorderedFloer.Isotopy.BirthDisc

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

/-- The bigon is swept out by vertical segments. -/
theorem IsFinger.exists_sweep (hD : D.IsFinger) : ∃ F : ℝ × ℝ → H.Surface, Continuous F ∧
    InjOn F (Ioo (-1) 1 ×ˢ Ioo 0 1) ∧ F '' (Ioo (-1) 1 ×ˢ Ioo 0 1) = D.bigon := by
  have hpos : ∀ {x : ℝ}, x ∈ Ioo (-1 : ℝ) 1 → 0 < 1 - x ^ 2 := fun {x} hx => by
    nlinarith [hx.1, hx.2]
  have hri : ∀ x y : ℝ, ((x : ℂ) + y * Complex.I).re = x ∧ ((x : ℂ) + y * Complex.I).im = y :=
    fun x y => by simp
  rw [hD.bigon_eq]
  refine ⟨fun q => D.chart.symm (q.1 + ((1 + q.2 * (1 - q.1 ^ 2) : ℝ) : ℂ) * Complex.I),
    D.continuous_symm.comp (by fun_prop), ?_, Subset.antisymm ?_ ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨x', t'⟩ - h
    have h1 := D.chart.symm.injOn (D.mem_target _) (D.mem_target _) h
    obtain rfl : x = x' := by
      rw [← (hri x _).1, h1, (hri x' _).1]
    have h3 := congrArg Complex.im h1
    rw [(hri _ _).2, (hri _ _).2] at h3
    exact congrArg (Prod.mk x) (mul_right_cancel₀ (hpos hx).ne' (add_left_cancel h3))
  · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have h1 := hpos hx
    refine ⟨_, ?_, rfl⟩
    rw [mem_ofPred_eq, (hri _ _).1, (hri _ _).2]
    refine ⟨hx, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]
  · rintro _ ⟨z, ⟨h1, hz⟩, rfl⟩
    have h2 := hpos h1
    refine ⟨(z.re, (z.im - 1) / (1 - z.re ^ 2)), ⟨h1, div_pos (by linarith [hz.1]) h2,
      (div_lt_one h2).2 (by linarith [hz.2])⟩, congrArg D.chart.symm (Complex.ext (hri _ _).1 ?_)⟩
    rw [(hri _ _).2, div_mul_cancel₀ _ h2.ne', add_sub_cancel]

/-- It is open. -/
theorem IsFinger.isOpen_bigon (hD : D.IsFinger) : IsOpen D.bigon := by
  obtain ⟨F, hF, hi, himg⟩ := hD.exists_sweep
  exact himg ▸ (Gluing.nonempty_homeomorph_rectangle (by norm_num) one_pos hF.continuousOn hi).1

/-- It is a region. -/
theorem IsFinger.connectedComponentIn_inside (hD : D.IsFinger) :
    connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ D.inside = D.bigon := by
  have hoff : D.bigon ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ (h | h)
    exacts [hz.1.ne' ((D.symm_mem_alphaSet_iff z).1 h), hz.2.ne ((D.symm_mem_betaSet_iff z).1 h)]
  have hin : D.inside ∈ D.bigon := by
    have h0 := hD.profile_eq 0 (by norm_num)
    exact (symm_mem_bigon_iff _).2 (by norm_num [h0])
  refine Subset.antisymm (fun a ha => ?_) ?_
  · by_contra h
    have h1 := hD.bigonDomain_eq_on_regions _ (hoff hin) a ha
    rw [hD.bigonDomain_apply.1, bigonDomain, indicator_of_notMem h] at h1
    exact zero_ne_one h1
  · obtain ⟨F, hF, -, himg⟩ := hD.exists_sweep
    exact (himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image F
      hF.continuousOn).subset_connectedComponentIn hin hoff

/-- The part of the bigon at a crossing of the finger. -/
theorem IsFinger.pointMeasureAt_corner (hD : D.IsFinger) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) D.bigonDomain
      (D.corner s) = 1 / 4 := by
  obtain ⟨e, he, rfl⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (e : ℝ) = s := by
    rcases hs with rfl | rfl
    exacts [⟨1, .inl rfl, by norm_num⟩, ⟨-1, .inr rfl, by norm_num⟩]
  obtain ⟨Ψ, hΨ, hax, h⟩ := hD.exists_quarterSums he
  obtain ⟨h1, h2, h3, h4⟩ := hD.bigonDomain_apply
  rw [pointMeasureAt_eq_sum (iUnion_const _) (iUnion_const _) hD.bigonDomain_eq_on_regions
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax),
    (h _ hD.bigonDomain_eq_on_regions).1, h1, h2, h3, h4]
  norm_num

/-- The other crossings do not contribute. -/
theorem IsFinger.pointMeasureAt_eq_zero (hD : D.IsFinger) {p : H.Surface}
    (hp : p ∈ H.alphaSet ∩ H.betaSet) (hpd : p ∉ D.disc) :
    pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) D.bigonDomain p =
      0 := by
  obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening H hp
  rw [pointMeasureAt_eq_sum (iUnion_const _) (iUnion_const _) hD.bigonDomain_eq_on_regions
    (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax),
    Finset.sum_eq_zero fun j _ => hD.bigonDomain_quadrantPoint hpd hΨ hax j]
  norm_num

/-- It is one of the regions of the two families. -/
theorem IsFinger.bigon_mem_regions (hD : D.IsFinger) :
    D.bigon ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) := by
  have h0 := hD.profile_eq 0 (by norm_num)
  refine ⟨D.inside, ?_, ?_⟩
  all_goals rw [BorderedFloer.offCurves_eq]
  · rintro (h | h)
    · exact absurd ((D.symm_mem_alphaSet_iff _).1 h) (by norm_num)
    · exact absurd ((D.symm_mem_betaSet_iff _).1 h) (by norm_num [h0])
  · exact hD.connectedComponentIn_inside

/-- The bigon has two corners. -/
theorem IsFinger.cornerCount_bigon (hD : D.IsFinger) :
    cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) D.bigon = 2 := by
  classical
  choose Ψ hΨ hax using fun p : {p : H.Surface // IsCrossing (fun _ : Fin 1 => H.alphaSet)
    (fun _ : Fin 1 => H.betaSet) p} =>
      exists_straightening H (EmbeddedDomain.mem_of_isCrossing H p.2)
  have hc := fun p => CornerChart.isCrossingChart_onUniv (hΨ p).target_eq (hΨ p).mem_source
    (hΨ p).map_self (hax p)
  rw [IND.cornerCount_eq_ncard hD.bigon_mem_regions (fun p => CornerChart.onUniv (Ψ p)) fun p => by
    rw [(EmbeddedDomain.curveUnion_curves H).1, (EmbeddedDomain.curveUnion_curves H).2]
    exact hc p]
  have hcr : ∀ s : ℝ, s = 1 ∨ s = -1 → IsCrossing (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) (D.corner s) := fun s hs => by
    obtain ⟨Ψ', hΨ', hax'⟩ := exists_straightening H
      ((hD.mem_curves_iff (D.disc_subset (corner_mem_disc hs))).2 (by
        rcases hs with rfl | rfl
        exacts [.inl rfl, .inr rfl]))
    exact EmbeddedDomain.isCrossing_of_chart H (CornerChart.isCrossingChart_onUniv hΨ'.target_eq
      hΨ'.mem_source hΨ'.map_self hax')
  have key : ∀ s (hs : s = 1 ∨ s = -1), ∃ j, ∀ i,
      (quadrantPoint (CornerChart.onUniv (Ψ ⟨D.corner s, hcr s hs⟩)) i : H.Surface) ∈ D.bigon ↔
        i = j := fun s hs => by
    have h := hD.pointMeasureAt_corner hs
    rw [pointMeasureAt_eq_sum (iUnion_const _) (iUnion_const _) hD.bigonDomain_eq_on_regions
      (hc ⟨D.corner s, hcr s hs⟩)] at h
    simp only [bigonDomain, indicator_apply, Pi.one_apply, Finset.sum_boole] at h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show Finset.card _ = 1 by
      exact_mod_cast (div_left_inj' (by norm_num : (4 : ℚ) ≠ 0)).1 h)
    exact ⟨j, fun i => by simpa using Finset.ext_iff.1 hj i⟩
  obtain ⟨j, hj⟩ := key 1 (.inl rfl)
  obtain ⟨j', hj'⟩ := key (-1) (.inr rfl)
  have hne : D.corner 1 ≠ D.corner (-1) := fun h => by
    have e := congrArg Complex.re (D.chart.symm.injOn (D.mem_target _) (D.mem_target _) h)
    norm_num at e
  rw [← Set.ncard_pair (a := ((⟨D.corner 1, hcr 1 (.inl rfl)⟩ : {p : H.Surface // _}), j))
    (b := (⟨D.corner (-1), hcr (-1) (.inr rfl)⟩, j')) fun h =>
      hne (congrArg (fun e => e.1.1) h)]
  congr 1
  ext ⟨⟨p, hp⟩, i⟩
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, Subtype.mk.injEq]
  by_cases hpd : p ∈ D.disc
  · rcases (hD.mem_curves_iff (D.disc_subset hpd)).1 (EmbeddedDomain.mem_of_isCrossing H hp) with
      rfl | rfl
    · rw [hj]
      simp [hne]
    · rw [hj']
      simp [hne.symm]
  · have h0 := hD.bigonDomain_quadrantPoint hpd (hΨ ⟨p, hp⟩) (hax ⟨p, hp⟩) i
    refine iff_of_false (fun h => ?_) ?_
    · rw [bigonDomain, indicator_of_mem h] at h0
      exact one_ne_zero h0
    · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
      exacts [hpd (corner_mem_disc (.inl rfl)), hpd (corner_mem_disc (.inr rfl))]

/-- **Its Euler measure.** -/
theorem IsFinger.eulerMeasure_bigonDomain (hD : D.IsFinger) :
    H.eulerMeasure D.bigonDomain = 1 / 2 := by
  classical
  have hmem : D.bigon ∈ (BorderedFloer.finite_regions (H := H)).toFinset :=
    (Set.Finite.mem_toFinset _).2 hD.bigon_mem_regions
  have hsec : ∀ j, H.sectorPoint j ∉ D.bigon := fun j hj => by
    obtain ⟨φ, -, hpt, -⟩ := FloerTheory.BorderedNice.exists_sector_angle H j
    refine disjoint_left.1 D.disjoint_source (D.disc_subset (hD.bigon_subset hj)) ?_
    rw [hpt]
    exact H.endChart.map_target (Gluing.mem_endChart_target H (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num))
  obtain ⟨F, hF, hi, himg⟩ := hD.exists_sweep
  have hball := (Gluing.nonempty_homeomorph_rectangle (by norm_num) one_pos hF.continuousOn hi).2
  rw [himg] at hball
  have hin : D.bigon.Nonempty := ⟨D.inside, by
    by_contra h
    exact zero_ne_one ((indicator_of_notMem h 1).symm.trans hD.bigonDomain_apply.1)⟩
  rw [FloerTheory.BorderedNice.eulerMeasure_eq_sum hD.bigonDomain_eq_on_regions,
    Finset.sum_eq_single_of_mem _ hmem]
  · simp only [FloerTheory.BorderedNice.regionMeasure, hsec, Finset.filter_false, Finset.card_empty,
      Cells.eulerCharacteristic_of_homeomorph_ball hball, hD.cornerCount_bigon]
    rw [regionValue, dif_pos hin, bigonDomain, indicator_of_mem hin.some_mem]
    norm_num
  · intro R hR hne
    have h0 : regionValue D.bigonDomain R = 0 := by
      rw [regionValue]
      split_ifs with h
      · refine indicator_of_notMem (fun hb => hne ?_) 1
        obtain ⟨x, -, rfl⟩ :=
          FloerTheory.BorderedNice.exists_eq_component ((Set.Finite.mem_toFinset _).1 hR)
        rw [connectedComponentIn_eq h.some_mem, ← hD.connectedComponentIn_inside]
        exact (connectedComponentIn_eq (hD.connectedComponentIn_inside.symm ▸ hb)).symm
      · rfl
    rw [h0, Int.cast_zero, zero_mul]

/-- **The index of the small bigon is one.** -/
theorem IsFinger.embeddedIndex_bigonDomain (hD : D.IsFinger) (x : D.PairIndex) :
    H.embeddedIndex (hD.unpair (.inr x)) x.1 D.bigonDomain [] = 1 := by
  have key : ∀ (y : H.Generator) {s t : ℝ}, (s = 1 ∧ t = -1 ∨ s = -1 ∧ t = 1) → D.corner s ∈ y.1 →
      D.corner t ∉ y.1 → (∑ᶠ a ∈ y.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) D.bigonDomain a) = 1 / 4 := fun y s t hst hs ht => by
    rw [finsum_mem_def, finsum_eq_single _ (D.corner s) fun a ha => ?_, indicator_of_mem hs]
    · exact hD.pointMeasureAt_corner (hst.imp And.left And.left)
    · by_cases hay : a ∈ y.1
      · have hc : a ∈ H.alphaSet ∩ H.betaSet := ⟨(y.2.1 hay).1.1, (y.2.1 hay).2⟩
        rw [indicator_of_mem hay]
        refine hD.pointMeasureAt_eq_zero hc fun had => ?_
        rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (hD.mem_curves_iff (D.disc_subset had)).1 hc with rfl | rfl
        exacts [ha rfl, ht hay, ht hay, ha rfl]
      · exact indicator_of_notMem hay _
  rw [AnalyticBorderedDiagram.embeddedIndex, hD.eulerMeasure_bigonDomain,
    key _ (.inr ⟨rfl, rfl⟩) (corner_mem_swapSet_iff.2.2 x.2)
      fun h => hD.corner_notMem x.1.2 x.2 (corner_mem_swapSet_iff.1.1 h),
    key _ (.inl ⟨rfl, rfl⟩) x.2 (hD.corner_notMem x.1.2 x.2)]
  norm_num [twiceIotaSequence]

end BorderedFloer.Isotopy.BirthDisc
