import Canon.Lemmas.Links.Proofs.Heegaard.FingerCount
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.EulerCount

/-!
# The regions under a finger

A finger of a beta circle across a region, between two of its boundary cycles, does not cut the
region in two: the parts on either side of the finger are joined round it. So only the tip of the
finger is a new region.

## Main results

* `Published.Links.Heegaard.card_region_finger`: a finger between two boundary cycles of a region
  adds one region.
-/

noncomputable section

open Set Filter Function
open Canon Canon.Floer.Heegaard CurveSystem CurveFrame FingerChart Nice
open Examples (E2)
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

/-- The part of the strip on the side `s` of the finger. -/
def besideFinger (s : Bool) : Set E2 :=
  {w | fingerProfile (w 0) < w 1 ∧ w 1 < 1 ∧ 0 < sgn s * w 0}

theorem isPreconnected_besideFinger (s : Bool) : IsPreconnected (besideFinger s) := by
  have h : besideFinger s = (fun q : ℝ × ℝ => (!₂[sgn s * q.1,
      fingerProfile (sgn s * q.1) + q.2 * (1 - fingerProfile (sgn s * q.1))] : E2)) ''
        (Ioi 1 ×ˢ Ioo 0 1) := by
    have hs : sgn s * sgn s = 1 := sgn_mul_self s
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : 1 < w 0 ^ 2 := fingerProfile_lt_one_iff.1 (h1.trans h2)
      have h5 : 0 < 1 - fingerProfile (w 0) := by linarith
      refine ⟨(sgn s * w 0, (w 1 - fingerProfile (w 0)) / (1 - fingerProfile (w 0))),
        ⟨?_, div_pos (by linarith) h5, (div_lt_one h5).2 (by linarith)⟩, ?_⟩
      · show 1 < sgn s * w 0
        nlinarith [show (sgn s * w 0) ^ 2 = w 0 ^ 2 by rw [mul_pow, pow_two (sgn s), hs, one_mul]]
      · ext l
        fin_cases l
        · simp [← mul_assoc, hs]
        · simp only [← mul_assoc, hs, one_mul]
          simp [div_mul_cancel₀ _ h5.ne']
    · rintro ⟨⟨x, t⟩, ⟨hx, ht0, ht1⟩, rfl⟩
      have hx' : (1 : ℝ) < x := hx
      have h4 : fingerProfile (sgn s * x) < 1 := fingerProfile_lt_one_iff.2 (by
        rw [mul_pow, pow_two (sgn s), hs, one_mul]; nlinarith)
      refine ⟨?_, ?_, ?_⟩
      · simp; nlinarith
      · simp; nlinarith
      · simp [← mul_assoc, hs]; linarith
  rw [h]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  have := contDiff_fingerProfile.continuous
  fun_prop

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H H' : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {F : H.CurveFrame o} {i j : Fin m}
  {u₁ u₂ : ℝ} {v v' : Bool} (FF : c.FingerFrame F H' i j u₁ u₂ v v')

omit [T2Space S] in
/-- The new quadrants are at the two points where the finger meets the alpha line. -/
theorem exists_new_eq (hf : c.IsFingered H') (r f l : Bool) :
    ∃ s : Bool, ((FF.new (r, f, l)).1 : S) = c.chart.symm !₂[sgn s, 1] := by
  rcases hf.crossings_eq.subset (FF.new (r, f, l)).1.2 with hp | hp | hp
  · obtain ⟨i₁, t₁, σ₁, v₁, h₁⟩ := F.exists_dartAt true (⟨_, hp⟩, 0)
    have h2 := (FF.insertion_alpha.dartAt h₁).1
    rw [FF.coe_old] at h2
    obtain ⟨rfl, n, hn⟩ := FF.frame.eq_of_core_eq ((FF.dartAt_alpha r f l).1.symm.trans h2)
    have h3 := h₁.mem_times
    rw [hn, F.times_add_int] at h3
    exact absurd h3 (FF.insertion_alpha.free r _ right_mem_uIcc)
  · exact ⟨true, hp⟩
  · exact ⟨false, hp⟩

/-- The quadrants beside the finger and before the alpha line are those of the two parts of the
strip, one at each new crossing. -/
theorem exists_besideFinger_region (hf : c.IsFingered H') (r : Bool) :
    ∃ s : Bool, ((FF.new (r, true, true)).1 : S) = c.chart.symm !₂[sgn s, 1] ∧
      c.chart.symm '' besideFinger s ⊆
        H'.regionSet (dartRegion FF.frame.isTransverse (FF.new (r, false, false))) := by
  obtain ⟨s, hs⟩ := exists_new_eq FF hf r true true
  refine ⟨s, hs, ?_⟩
  set D := FF.new (r, true, true)
  set c₁ := dartChart FF.frame.isTransverse D.1
  have hps : (D.1 : S) ∈ c.chart.source := hs ▸ c.symm_mem_source _
  obtain ⟨sA, hsA⟩ : ∃ s : Bool, ∀ᶠ z in 𝓝 (D.1 : S), ∀ e : Bool,
      0 < sgn e * (c.chart z 1 - (fun _ => (1 : ℝ)) (c.chart z 0)) →
        0 < sgn (s == e) * c₁.chart z 1 := by
    refine exists_side_eventually hps c₁.mem_source c₁.apply_eq_zero continuous_const ?_
    filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source,
      c.chart.open_source.mem_nhds hps] with z hz hz'
    rw [← c₁.alpha_iff z hz, hf.alphaUnion_eq]
    exact c.alpha_iff z hz'
  obtain ⟨sB, hsB⟩ : ∃ s : Bool, ∀ᶠ z in 𝓝 (D.1 : S), ∀ e : Bool,
      0 < sgn e * (c.chart z 1 - fingerProfile (c.chart z 0)) →
        0 < sgn (s == e) * c₁.chart z 0 := by
    refine exists_side_eventually hps c₁.mem_source c₁.apply_eq_zero
      contDiff_fingerProfile.continuous ?_
    filter_upwards [c₁.chart.open_source.mem_nhds c₁.mem_source,
      c.chart.open_source.mem_nhds hps] with z hz hz'
    rw [← c₁.beta_iff z hz]
    exact hf.beta_iff z hz'
  -- the quadrant on given sides of the alpha line and of the finger
  let Q : Bool → Bool → H'.Dart := fun f b => (D.1, quad true (sB == b) (sA == f))
  let P : Bool → Bool → ℝ → S := fun f b e =>
    c.chart.symm !₂[sgn s * (1 + sgn b * e), 1 + sgn f * e]
  have hP : ∀ f b, Tendsto (P f b) (𝓝[>] 0) (𝓝 (D.1 : S)) := fun f b =>
    tendsto_nhdsWithin_of_tendsto_nhds ((c.continuous_symm.comp (by fun_prop)).tendsto' 0 _
      (by simp [hs]))
  have hsign : ∀ f b, ∀ e ∈ Ioo (0 : ℝ) (1 / 10), 0 < sgn f * (c.chart (P f b e) 1 - 1) ∧
      0 < sgn b * (c.chart (P f b e) 1 - fingerProfile (c.chart (P f b e) 0)) := by
    intro f b e ⟨h0, h1⟩
    have h2 : fingerProfile (sgn s * (1 + sgn b * e)) = 2 - (1 + sgn b * e) ^ 2 := by
      have h3 : (sgn s * (1 + sgn b * e)) ^ 2 = (1 + sgn b * e) ^ 2 := by
        rw [mul_pow, pow_two (sgn s), sgn_mul_self, one_mul]
      rw [fingerProfile_eq, h3]
      rw [h3]
      cases b <;> simp only [sgn_true, sgn_false] <;> nlinarith
    simp only [P, c.apply_symm]
    constructor
    · cases f <;> simp [h0]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]
      cases f <;> cases b <;> simp only [sgn_true, sgn_false] <;> nlinarith
  have hQ : ∀ f b, ∀ᶠ e in 𝓝[>] 0,
      P f b e ∈ H'.regionSet (dartRegion FF.frame.isTransverse (Q f b)) := by
    intro f b
    filter_upwards [(hP f b).eventually hsA, (hP f b).eventually hsB,
      (hP f b).eventually (c₁.chart.open_source.mem_nhds c₁.mem_source),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with e h1 h2 h3 he
    exact mem_regionSet_dartRegion _ (Q f b) h3 (mem_openQuadrant_quad
      (by simpa [axisMap] using h2 _ (hsign f b e he).2)
      (by simpa [axisMap] using h1 _ (hsign f b e he).1))
  -- the tip is beyond the line and inside the finger
  obtain ⟨f, b, hD⟩ : ∃ f b, Q f b = D := by
    obtain ⟨σ, w, h⟩ := exists_quad_eq true D.2
    refine ⟨sA == w, sB == σ, Prod.ext rfl ?_⟩
    rw [← h]
    simp only [Q]
    congr 1
    · cases sB <;> cases σ <;> rfl
    · cases sA <;> cases w <;> rfl
  obtain ⟨z, hzt, hz⟩ := FF.exists_mem_tip r
  have htip := hf.regionSet_subset_tip F.isOpen_complement FF.frame.isOpen_complement hz hzt
  obtain ⟨e, he, heI⟩ := ((hQ f b).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num))).exists
  rw [hD] at he
  have het := (c.mem_image_symm_iff (c.symm_mem_source _) _).1 (htip he)
  obtain ⟨h1, h2⟩ := hsign f b e heI
  obtain rfl : f = true := by
    cases f
    · simp at h1
      exact absurd het.1 (by linarith)
    · rfl
  obtain rfl : b = false := by
    cases b
    · rfl
    · simp at h2
      exact absurd het.2 (by linarith)
  have hopp : FF.new (r, false, false) = Q false true := by
    have h3 : H'.flipDart true (H'.flipDart false D) = FF.new (r, false, false) := by
      rw [FF.flipDart_false_new, FF.flipDart_true_new]
      rfl
    rw [← h3, ← hD]
    refine Prod.ext rfl ?_
    simp only [Q, flipDart]
    rw [show flipSide false (quad true (sB == false) (sA == true)) =
      quad true (!(sB == false)) (sA == true) from (quad_not_left true _ _).symm, ← quad_not]
    congr 1
    · cases sB <;> rfl
    · cases sA <;> rfl
  rw [hopp]
  obtain ⟨e, he, heI⟩ := ((hQ false true).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num))).exists
  refine subset_regionSet_of_isPreconnected ((isPreconnected_besideFinger s).image _
    c.continuous_symm.continuousOn) ?_ (mem_image_of_mem _ ?_) he
  · rintro _ ⟨w, ⟨h1, h2, -⟩, rfl⟩
    rw [hf.mem_complement_iff (c.symm_mem_source _), c.apply_symm]
    exact ⟨h2.ne, h1.ne'⟩
  · obtain ⟨h1, h2⟩ := hsign false true e heI
    simp only [P, c.apply_symm] at h1 h2
    refine ⟨by simpa using h2, by simpa using h1, ?_⟩
    have : (0 : ℝ) < 1 + e := by linarith [heI.1]
    simpa [← mul_assoc, sgn_mul_self] using this

include F in
/-- In the region of the strip each point off the cut is joined off it to a point of the strip. -/
theorem exists_strip_mem_component (c : H.FingerChart o) {z : S}
    (hz : z ∈ H.regionSet c.stripRegion \ c.cut) (hcut : IsOpen (H.complement \ c.cut)) :
    ∃ w : E2, w 1 ∈ Ioo 0 1 ∧ c.chart.symm w ∈
      connectedComponentIn (H.regionSet c.stripRegion \ c.cut) z := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  set R := H.regionSet c.stripRegion
  have hRo : IsOpen R := isOpen_regionSet F.isOpen_complement _
  have hRc : IsPreconnected R := by
    rw [show R = _ from regionSet_eq_connectedComponentIn hz.1]
    exact isPreconnected_connectedComponentIn
  have hRcut : IsOpen (R \ c.cut) := by
    have h : R \ c.cut = R ∩ (H.complement \ c.cut) :=
      Set.ext fun w => ⟨fun h => ⟨h.1, regionSet_subset_complement _ h.1, h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩
    exact h ▸ hRo.inter hcut
  by_contra! hcon
  set Y := connectedComponentIn (R \ c.cut) z
  set strip := c.chart.symm '' {w : E2 | w 1 ∈ Ioo 0 1}
  have hstrip : IsOpen strip := c.isOpenEmbedding_symm.isOpenMap _
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  set V := strip ∪ ⋃ y ∈ (R \ c.cut) \ Y, connectedComponentIn (R \ c.cut) y
  have hcutne : (!₂[0, 1 / 2] : E2) 0 = 0 ∧ (!₂[0, 1 / 2] : E2) 1 ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨y, -, hyY, hyV⟩ := hRc Y V hRcut.connectedComponentIn
    (hstrip.union (isOpen_biUnion fun y _ => hRcut.connectedComponentIn)) (fun y hy => by
      by_cases hyc : y ∈ c.cut
      · obtain ⟨w, hw, rfl⟩ := hyc
        exact Or.inr (Or.inl ⟨w, hw.2, rfl⟩)
      by_cases hyY : y ∈ Y
      · exact Or.inl hyY
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨y, ⟨⟨hy, hyc⟩, hyY⟩,
          mem_connectedComponentIn ⟨hy, hyc⟩⟩)))
    ⟨z, hz.1, mem_connectedComponentIn hz⟩
    ⟨_, c.symm_mem_stripRegion hcutne.2, Or.inl ⟨_, hcutne.2, rfl⟩⟩
  rcases hyV with ⟨w, hw, rfl⟩ | hyV
  · exact hcon w hw hyY
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyV
    refine hx.2 ?_
    show x ∈ connectedComponentIn _ z
    rw [connectedComponentIn_eq hyY, ← connectedComponentIn_eq hyx]
    exact mem_connectedComponentIn hx.1

include FF in
/-- A finger between two boundary cycles of a region adds one region, its tip. -/
theorem card_region_finger [Finite H.Region] [Finite H'.Region] (hf : c.IsFingered H')
    (hi : u₁ ∉ F.times false i) (hj : u₂ ∉ F.times true j)
    (hdis : sideCycle F false i u₁ hi v ≠ sideCycle F true j u₂ hj v') :
    Nat.card H'.Region = Nat.card H.Region + 1 := by
  refine le_antisymm ?_ (FF.card_region_lt hf)
  have ho := F.isOpen_complement
  have ho' := FF.frame.isOpen_complement
  obtain ⟨E, hEs, hEt, -, hEmid⟩ := hf.exists_regionsHomeomorph ho ho'
  have hEm : ∀ {z}, z ∈ H.complement \ c.cut → E z ∈ H'.complement := fun hz =>
    (hEt.subset (E.map_source (hEs.symm ▸ hz))).1
  -- the two sides of the finger are in one region
  have hface := sameFace_new FF (fun t a ht ha h => hdis (by
    rw [sideCycle_eq_of_onEdge hi ht, sideCycle_eq_of_onEdge hj ha]
    exact congrArg Sum.inl (Quot.eqvGen_sound h))) hi hj
  obtain ⟨s, hs, hsR⟩ := exists_besideFinger_region FF hf true
  obtain ⟨s', hs', hsR'⟩ := exists_besideFinger_region FF hf false
  rw [← hface.dartRegion_eq] at hsR'
  set Q := dartRegion FF.frame.isTransverse (FF.new (true, false, false))
  have hss : s' ≠ s := by
    rintro rfl
    have hp : ∀ p, (FF.new p).1 = (FF.new (true, true, true)).1 := fun ⟨r, f, l⟩ => by
      refine Subtype.ext (((FF.dartAt_alpha r f l).1.trans
        (FF.dartAt_alpha r true true).1.symm).trans ?_)
      cases r
      exacts [hs'.trans hs.symm, rfl]
    have h := Fintype.card_le_of_injective (fun p => (FF.new p).2) fun p p' h =>
      new_injective FF (Prod.ext ((hp p).trans (hp p').symm) h)
    simp at h
  have hside : ∀ b, c.chart.symm '' besideFinger b ⊆ H'.regionSet Q := by
    intro b
    by_cases hb : b = s
    · exact hb ▸ hsR
    · obtain rfl : b = s' := by cases b <;> cases s <;> simp_all
      exact hsR'
  have hcon : ∀ {Y : Set S} {x y : S} {R' : H'.Region}, IsPreconnected Y →
      Y ⊆ H.complement \ c.cut → x ∈ Y → y ∈ Y → E x ∈ H'.regionSet R' →
      E y ∈ H'.regionSet R' := by
    intro Y x y R' hY hsub hx hy hR
    refine subset_regionSet_of_isPreconnected (hY.image E (E.continuousOn.mono (hsub.trans hEs.ge)))
      ?_ (mem_image_of_mem E hx) hR (mem_image_of_mem E hy)
    rintro _ ⟨w, hw, rfl⟩
    exact hEm (hsub hw)
  have hstrip : ∀ z ∈ H.regionSet c.stripRegion \ c.cut, E z ∈ H'.regionSet Q := by
    intro z hz
    obtain ⟨w, hw, hwY⟩ := exists_strip_mem_component (F := F) c hz (hEs ▸ E.open_source)
    have hsub : connectedComponentIn (H.regionSet c.stripRegion \ c.cut) z ⊆ H.complement \ c.cut :=
      (connectedComponentIn_subset _ _).trans
        (sdiff_subset_sdiff_left (regionSet_subset_complement _))
    have hwd : w ∈ fingerDomain := by
      have := (c.mem_complement_diff_cut_iff (c.symm_mem_source w)).1 (hsub hwY)
      rwa [c.apply_symm] at this
    obtain ⟨w', hw', -, -, h3⟩ := hEmid w hwd
    obtain ⟨h4, h5, h6⟩ := h3 hw
    obtain ⟨b, hb⟩ := exists_sgn_mul_pos (a := w' 0) (right_ne_zero_of_mul h6.ne')
    refine hcon isPreconnected_connectedComponentIn hsub hwY (mem_connectedComponentIn hz) ?_
    rw [hw']
    exact hside b ⟨w', ⟨h4, h5, hb⟩, rfl⟩
  -- a point off the cut in each region
  have hpt : ∀ R : H.Region, ∃ z ∈ H.regionSet R, z ∉ c.cut := fun R => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    by_cases hzc : z ∈ c.cut
    · refine ⟨c.chart.symm !₂[1, 1 / 2], ?_, ?_⟩
      · rw [eq_of_mem_regionSet (mem_regionSet.2 ⟨hz, rfl⟩) (c.cut_subset_stripRegion hzc)]
        exact c.symm_mem_stripRegion (by norm_num)
      · rintro ⟨w, ⟨hw, -⟩, he⟩
        have := congrArg (fun z => c.chart z 0) he
        simp [c.apply_symm, hw] at this
    · exact ⟨z, mem_regionSet.2 ⟨hz, rfl⟩, hzc⟩
  choose p hp hpc using hpt
  obtain ⟨q, hqt, hq⟩ := FF.exists_mem_tip true
  let Φ : H.Region ⊕ Unit → H'.Region := Sum.elim
    (fun R => ConnectedComponents.mk ⟨E (p R), hEm ⟨regionSet_subset_complement R (hp R), hpc R⟩⟩)
    fun _ => dartRegion FF.frame.isTransverse (FF.new (true, true, true))
  have hΦ : Surjective Φ := by
    intro R'
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R'
    have hyR : y ∈ H'.regionSet (ConnectedComponents.mk ⟨y, hy⟩) := mem_regionSet.2 ⟨hy, rfl⟩
    by_cases hyt : y ∈ c.tip
    · refine ⟨.inr (), eq_of_mem_regionSet (z := y) ?_ hyR⟩
      obtain ⟨φ⟩ := nonempty_homeomorph_fingerTip
      have : PreconnectedSpace fingerTip :=
        have := Subtype.preconnectedSpace (convex_ball (0 : E2) 1).isPreconnected
        φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
      have htip := isPreconnected_iff_preconnectedSpace.2 this
      exact subset_regionSet_of_isPreconnected
        (htip.image _ c.continuous_symm.continuousOn) hf.tip_subset_complement hqt hq hyt
    · have hyE : y ∈ E.target := hEt.symm ▸ ⟨hy, hyt⟩
      have hx := hEs.subset (E.map_target hyE)
      refine ⟨.inl (ConnectedComponents.mk ⟨_, hx.1⟩), eq_of_mem_regionSet (z := y) ?_ hyR⟩
      set R : H.Region := ConnectedComponents.mk ⟨_, hx.1⟩
      have hxR : E.symm y ∈ H.regionSet R := mem_regionSet.2 ⟨hx.1, rfl⟩
      have hpR : E (p R) ∈ H'.regionSet (Φ (.inl R)) := mem_regionSet.2 ⟨_, rfl⟩
      rw [← E.right_inv hyE]
      by_cases hRs : R = c.stripRegion
      · rw [eq_of_mem_regionSet hpR (hstrip (p R) ⟨hRs ▸ hp R, hpc R⟩)]
        exact hstrip _ ⟨hRs ▸ hxR, hx.2⟩
      · refine hcon (Y := H.regionSet R) ?_ (fun w hw => ⟨regionSet_subset_complement R hw,
          fun hwc => hRs (eq_of_mem_regionSet hw (c.cut_subset_stripRegion hwc))⟩) (hp R) hxR hpR
        rw [regionSet_eq_connectedComponentIn hxR]
        exact isPreconnected_connectedComponentIn
  have h := Nat.card_le_card_of_surjective Φ hΦ
  rwa [Nat.card_sum, Nat.card_unique (α := Unit)] at h

end Published.Links.Heegaard

end
