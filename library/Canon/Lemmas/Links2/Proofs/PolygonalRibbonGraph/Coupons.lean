import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.Thickening

/-!
# Embedded ribbon graphs with coupons

The coupons are points in the proof that a ribbon graph has one value in every ribbon category, and
upright rectangles in an official embedded ribbon graph. With small rectangles in the place of the
points the conditions of the proof become the official ones.

## Main results

* `Published2.Links.PolygonalRibbonGraph.eventually_isEmbedded_iff`: the comparison of the
  conditions.
* `Published2.Links.PolygonalRibbonGraph.exists_toLayout_eq`: it covers all ribbon graphs of the
  proof whose ends have their framings towards the viewer.
-/

open CategoryTheory RibbonGraphB Set Filter Canon Canon.Skein.RibbonLevel
  Published2.PolygonalRibbonGraph
open scoped Topology

universe v u

namespace Published2.Links.PolygonalRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : PolygonalRibbonGraph C} {L : Layout Γ}

/-- The parts of the segments that belong to the coupons become small. -/
theorem eventually_cut {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s b, |cut L δ s b| < ε := by
  refine eventually_all.2 fun s => eventually_all.2 fun b => nhdsWithin_le_nhds ?_
  have h : Continuous fun δ => cut L δ s b := by
    unfold cut
    rcases endNode Γ s b with v | p
    · exact continuous_const
    · simp only [Sum.elim_inr]
      split_ifs <;> fun_prop
  have h0 : cut L 0 s b = 0 := by
    unfold cut
    rcases endNode Γ s b with v | p <;> simp
  have := h.abs.tendsto 0
  rw [h0, abs_zero] at this
  exact this.eventually (gt_mem_nhds hε)

/-- A point of an old segment stays on it, if it is no coupon. -/
theorem eventually_mem {s : Fin Γ.segments} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ b (p : Port Γ.row), endNode Γ s b = .inr p.1 → t ≠ if b then 1 else 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ t' ∈ Icc (0 : ℝ) 1,
      (1 - t') * cut L δ s false + t' * (1 - cut L δ s true) = t := by
  have hcut {b} (hb : t = if b then 1 else 0) (δ : ℝ) : cut L δ s b = 0 := by
    rcases hn : endNode Γ s b with v | p
    · simp [cut, hn]
    · by_cases hp : p.1.isRight
      · exact absurd hb (h b ⟨p, hp⟩ hn)
      · simp [cut, hn, hp]
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), cut L δ s false ≤ t := by
    rcases ht.1.eq_or_lt with rfl | h0
    · exact .of_forall fun δ => (hcut (by simp) δ).le
    · filter_upwards [eventually_cut (L := L) h0] with δ h
      exact (le_abs_self _).trans (h s false).le
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), cut L δ s true ≤ 1 - t := by
    rcases ht.2.eq_or_lt with rfl | h1
    · exact .of_forall fun δ => by rw [hcut (by simp) δ, sub_self]
    · filter_upwards [eventually_cut (L := L) (sub_pos.2 h1)] with δ h
      exact (le_abs_self _).trans (h s true).le
  filter_upwards [h0, h1, eventually_cut (L := L) (ε := 1 / 4) (by norm_num)] with δ h0 h1 h2
  have h3 := abs_lt.1 (h2 s false)
  have h4 := abs_lt.1 (h2 s true)
  have h5 : 0 < 1 - cut L δ s true - cut L δ s false := by linarith [h3.2, h4.2]
  refine ⟨(t - cut L δ s false) / (1 - cut L δ s true - cut L δ s false),
    ⟨div_nonneg (by linarith) h5.le, (div_le_one h5).2 (by linarith)⟩, ?_⟩
  field_simp
  ring

section

variable {δ : ℝ} (h0 : 0 < δ) (hcut : ∀ s b, |cut L δ s b| < 1 / 4)
  (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c) (D : (thicken L δ).IsEmbedded)
include h0 hpoint D

/-- No old segment meets the point of a coupon. -/
theorem lower_notMem (s : Fin Γ.segments) (c : Fin Γ.coupons) :
    L.lower c ∉ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1 := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, hic⟩ := (isEmbedded_iff_endNode _).1 D
  have hw : 0 < width L := by
    unfold width
    positivity
  have h1 := mul_pos h0 hw
  have h2 : L.lower c ∈ Icc ((thicken L δ).lower c) ((thicken L δ).upper c) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · change (L.lower c).1 - δ * 0 ≤ (L.lower c).1
      linarith
    · change (L.lower c).2.1 - δ * width L ≤ (L.lower c).2.1
      linarith
    · change (L.lower c).2.2 - δ * 1 ≤ (L.lower c).2.2
      linarith
    · change (L.lower c).1 ≤ (L.lower c).1 + δ * 0
      linarith
    · change (L.lower c).2.1 ≤ (L.lower c).2.1 + δ * width L
      linarith
    · change (L.lower c).2.2 ≤ (L.lower c).2.2 + δ * 1
      linarith
  obtain ⟨top, i, e⟩ := hic _ c ⟨h, h2⟩
  have e := (place_thicken L δ ⟨⟨.base c top, i⟩, rfl⟩).symm.trans e.symm
  rw [hpoint] at e
  have h3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
  change (L.lower c).2.2 + δ * sense ⟨.base c top, i⟩ = (L.lower c).2.2 at h3
  have h4 := sense_mul_self (Γ := Γ) ⟨.base c top, i⟩
  have h5 : δ * sense (Γ := Γ) ⟨.base c top, i⟩ = 0 := by linarith
  rw [(mul_eq_zero.1 h5).resolve_left h0.ne'] at h4
  norm_num at h4

include hcut

omit h0 hpoint in
/-- The strands leave the faces vertically. -/
theorem vertical_of_thicken {p : Place Γ.row} (hp : ¬ p.1.isRight) :
    ∃ k > 0, along L p = (0, 0, sense p * k) := by
  have h1 : endNode Γ (strandAt p).1 (strandAt p).2 = .inr p := endNode_eq_inr_iff.2 rfl
  obtain ⟨-, -, -, hv, -⟩ := (isEmbedded_iff_endNode _).1 D
  obtain ⟨k, hk, e⟩ := hv (segmentIndex (.inl (strandAt p).1)) (strandAt p).2 p (by
    rw [endNode_withLegs, legNode, h1, Sum.elim_inr, dif_neg hp]
    rfl)
  have h3 := (abs_lt.1 (hcut (strandAt p).1 !(strandAt p).2)).2
  have h4 : 0 < 1 - cut L δ (strandAt p).1 !(strandAt p).2 := by linarith
  refine ⟨(1 - cut L δ (strandAt p).1 !(strandAt p).2)⁻¹ * k, by positivity, ?_⟩
  rw [endAt_old, Bool.not_not, h1, show (thicken L δ).place p = L.place p from if_neg hp] at e
  have h5 : (1 - cut L δ (strandAt p).1 !(strandAt p).2) • along L p = (0, 0, sense p * k) := by
    rw [← add_right_inj (L.place p)]
    refine Eq.trans ?_ e
    simp only [spot, Sum.elim_inr, along, AffineMap.lineMap_apply_module]
    module
  rw [← inv_smul_smul₀ h4.ne' (along L p), h5]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
  ring

/-- The strands leave the coupons and the faces upwards or downwards. -/
theorem rise_of_thicken (p : Place Γ.row) : 0 < sense p * (along L p).2.2 := by
  have h1 : endNode Γ (strandAt p).1 (strandAt p).2 = .inr p := endNode_eq_inr_iff.2 rfl
  by_cases hp : p.1.isRight
  · by_contra! h
    obtain ⟨c, hc⟩ := exists_coupon hpoint ⟨p, hp⟩
    refine lower_notMem h0 hpoint D (strandAt p).1 c ?_
    have h2 : cut L δ (strandAt p).1 (strandAt p).2 ≤ 0 := by
      rw [cut, h1, Sum.elim_inr, if_pos hp]
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) h
    have h3 := (abs_lt.1 (hcut (strandAt p).1 !(strandAt p).2)).2
    rw [segment_end (fun b => (endAt (thicken L δ) (segmentIndex (.inl (strandAt p).1)) b).1)
      (strandAt p).2, endAt_old, endAt_old, Bool.not_not, segment_eq_image_lineMap]
    generalize cut L δ (strandAt p).1 (strandAt p).2 = x at h2
    generalize cut L δ (strandAt p).1 (!(strandAt p).2) = y at h3
    have h4 : 0 < 1 - y - x := by linarith
    refine ⟨-x / (1 - y - x), ⟨div_nonneg (by linarith) h4.le, (div_le_one h4).2 (by linarith)⟩, ?_⟩
    have h5 : (1 - -x / (1 - y - x)) * x + -x / (1 - y - x) * (1 - y) = 0 := by
      field_simp
      ring
    change AffineMap.lineMap (AffineMap.lineMap _ _ x) (AffineMap.lineMap _ _ y) _ = _
    rw [lineMap_cut, h5, AffineMap.lineMap_apply_zero, h1]
    exact hc
  · obtain ⟨k, hk, e⟩ := vertical_of_thicken hcut D hp
    rw [e, ← mul_assoc, sense_mul_self, one_mul]
    exact hk

end

/-- A point of a segment is the point of a coupon at its end, or it stays on what is left of the
segment. -/
theorem eventually_mem_segment (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c)
    {s : Fin Γ.segments} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true))) :
    (∃ b c top i, endNode Γ s b = .inr ⟨.base c top, i⟩ ∧ q = L.lower c) ∨
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
        (endAt (thicken L δ) (segmentIndex (.inl s)) true).1 := by
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  by_cases h : ∀ b (p : Port Γ.row), endNode Γ s b = .inr p.1 → t ≠ if b then 1 else 0
  · right
    filter_upwards [eventually_mem (L := L) ht h] with δ ⟨t', ht', e⟩
    exact (segment_eq_image_lineMap ℝ _ _).ge ⟨t', ht', by rw [point_old, e]⟩
  · left
    push Not at h
    obtain ⟨b, ⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩, hb, rfl⟩ := h
    · cases hi
    · refine ⟨b, c, top, i, hb, ?_⟩
      rw [lineMap_end, hb]
      exact hpoint c top i

/-- If small coupons in the place of points make an embedded ribbon graph, then it satisfies the
conditions of the proof. -/
theorem isPointed_of_eventually (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c)
    (H : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (thicken L δ).IsEmbedded) : IsPointed L := by
  obtain ⟨δ, ⟨h0, hcut⟩, D⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_cut (L := L) (ε := 1 / 4) (by norm_num))).and H).exists
  have h0 : 0 < δ := h0
  have hrise := rise_of_thicken h0 hcut hpoint D
  obtain ⟨hc, hv, hp, -, -, ht, -, hd, -⟩ := (isEmbedded_iff_endNode _).1 D
  have hinj : Function.Injective L.lower := fun c c' h => by
    by_contra hcc
    obtain ⟨h1, h2, -, h3, -⟩ := hc c
    have h4 : (thicken L δ).lower c ∈ Icc ((thicken L δ).lower c) ((thicken L δ).upper c) :=
      ⟨le_rfl, h1.le, h2.le, h3.le⟩
    exact disjoint_left.1 (hd hcc) h4 (by simpa [thicken, h] using h4)
  refine ⟨fun v => ?_, fun c => ?_, hinj, hrise, fun c top i j hij => ?_, fun s t ht => ?_,
    fun s s' v hs hs' t ht' => ?_, fun s s' hs q hq => ?_, fun s c hs => ?_⟩
  · have := hv (cornerIndex (.inl v))
    simpa [thicken, thickSpot] using this
  · obtain ⟨-, -, h1, -, h2⟩ := hc c
    change 0 < (L.lower c).2.2 - δ * 1 at h1
    change (L.lower c).2.2 + δ * 1 < 1 at h2
    constructor <;> linarith
  · have h1 (i) : ((thicken L δ).place ⟨.base c top, i⟩).2.1 = (L.lower c).2.1 +
        δ * (2 * (slope L ⟨.base c top, i⟩).2.1) := by
      rw [← hpoint c top i]
      exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (place_thicken L δ ⟨⟨.base c top, i⟩, rfl⟩)
    have h2 := (hp (.base c top) i).2 j hij
    rw [h1, h1] at h2
    have h3 := lt_of_mul_lt_mul_left (lt_of_add_lt_add_left h2) h0.le
    linarith
  · by_cases h : ∀ b (p : Port Γ.row), endNode Γ s b = .inr p.1 → t ≠ if b then 1 else 0
    · obtain ⟨δ, ⟨⟨t', ht', e⟩, hcut⟩, D⟩ := (((eventually_mem (L := L) ht h).and
        (eventually_cut (L := L) (ε := 1 / 4) (by norm_num))).and H).exists
      obtain ⟨-, -, -, -, hf, -⟩ := (isEmbedded_iff_endNode _).1 D
      have h1 := (abs_lt.1 (hcut s false)).2
      have h2 := (abs_lt.1 (hcut s true)).2
      have := hf (segmentIndex (.inl s)) t' ht'
      rwa [dir_old, framing_old, linearIndependent_pair_smul (by linarith), e] at this
    · push Not at h
      obtain ⟨b, p, hb, rfl⟩ := h
      have h1 := hrise p.1
      rw [along, endNode_eq_inr_iff.1 hb] at h1
      have h2 : spot L (.inr p.1) = L.place p.1 := rfl
      have h3 := right_ne_zero_of_mul h1.ne'
      refine linearIndependent_of_height ?_ ?_ ?_
      · rw [← h2, ← hb] at h3
        cases b
        · exact h3
        · exact fun h => h3 (by
            rw [← neg_eq_zero, ← h]
            exact neg_sub _ _)
      · cases b <;> simp [hb, flatFrame, p.2]
      · cases b <;> simp [hb, flatFrame, p.2] <;> split_ifs <;> norm_num
  · have h1 := (abs_lt.1 (hcut s false)).2
    have h2 := (abs_lt.1 (hcut s true)).2
    have h3 := (abs_lt.1 (hcut s' false)).2
    have h4 := (abs_lt.1 (hcut s' true)).2
    have := ht (segmentIndex (.inl s)) (segmentIndex (.inl s')) (cornerIndex (.inl v))
      ((endNode_withLegs_eq_inl Γ).2 (by simp [legNode, hs]))
      ((endNode_withLegs_eq_inl Γ).2 (by simp [legNode, hs']))
    rw [dir_old, dir_old] at this
    have h5 : 0 < 1 - cut L δ s false - cut L δ s true := by linarith
    have h6 : 0 < 1 - cut L δ s' false - cut L δ s' true := by linarith
    have h7 := linearIndependent_add_smul this
      (c := (1 - t) / (1 - cut L δ s false - cut L δ s true))
      (c' := t / (1 - cut L δ s' false - cut L δ s' true))
      (div_nonneg (by linarith [ht'.2]) h5.le) (div_nonneg ht'.1 h6.le) (by
        rcases ht'.1.eq_or_lt with rfl | h8
        · simpa using h5
        · have := div_pos h8 h6
          have := div_nonneg (sub_nonneg.2 ht'.2) h5.le
          linarith)
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ h5.ne', div_mul_cancel₀ _ h6.ne',
      ← AffineMap.lineMap_apply_module] at h7
    simpa [thicken, thickNormal] using h7
  · obtain ⟨b, c, top, i, -, e⟩ | h := eventually_mem_segment hpoint hq.1
    · exact .inr ⟨c, e⟩
    obtain ⟨b, c, top, i, -, e⟩ | h' := eventually_mem_segment hpoint hq.2
    · exact .inr ⟨c, e⟩
    obtain ⟨δ, ⟨h, h'⟩, D⟩ := ((h.and h').and H).exists
    obtain ⟨-, -, -, -, -, -, hi, -⟩ := (isEmbedded_iff_endNode _).1 D
    obtain ⟨v, b, hv, h1, h2⟩ := hi _ _
      (fun h => hs (Sum.inl.inj (segmentIndex.injective h))) ⟨h, h'⟩
    obtain ⟨v, rfl⟩ := cornerIndex.surjective v
    have h1 := (endNode_withLegs_eq_inl Γ).1 h1
    have h2 := (endNode_withLegs_eq_inl Γ).1 h2
    obtain v | ⟨p, i⟩ := v
    · obtain ⟨_, e1, h1⟩ := exists_of_legNode_eq Γ h1
      obtain ⟨_, e2, h2⟩ := exists_of_legNode_eq Γ h2
      cases e1
      cases e2
      exact .inl ⟨v, b, by simpa [thicken, thickSpot] using hv, h1, h2⟩
    · have h1 := eq_of_legNode h1
      have h2 := eq_of_legNode h2
      cases b <;> cases hb : (strandAt p.1).2 <;> simp [hb] at h1 h2
  · obtain ⟨b, c', top, i, hb, e⟩ | h := eventually_mem_segment hpoint hs
    · obtain rfl := hinj e
      exact ⟨b, top, i, hb⟩
    · obtain ⟨δ, ⟨h0, h⟩, D⟩ := ((eventually_mem_nhdsWithin.and h).and H).exists
      exact absurd h (lower_notMem h0 hpoint D s c)

/-- **Ribbon graphs with small coupons.** A ribbon graph whose coupons are points is admissible in
the sense of the proof, with strands attached to the faces from left to right and vertically, if and
only if all sufficiently small coupons in the place of the points give an official embedded ribbon
graph. -/
theorem eventually_isEmbedded_iff (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c)
    (hface : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top)) :
    (∀ᶠ δ in 𝓝[>] (0 : ℝ), (thicken L δ).IsEmbedded) ↔ (toLayout L).IsAdmissible ∧
      (∀ top i j, i < j → (L.place ⟨.face top, i⟩).2.1 < (L.place ⟨.face top, j⟩).2.1) ∧
      ∀ top i, (along L ⟨.face top, i⟩).1 = 0 ∧ (along L ⟨.face top, i⟩).2.1 = 0 := by
  constructor
  · intro H
    obtain ⟨δ, hcut, D⟩ := ((eventually_cut (L := L) (ε := 1 / 4) (by norm_num)).and H).exists
    have hplace top i : L.place ⟨.face top, i⟩ ∈ L.side (.face top) ∧
        ∀ j, i < j → (L.place ⟨.face top, i⟩).2.1 < (L.place ⟨.face top, j⟩).2.1 :=
      D.place (.face top) i
    refine ⟨isAdmissible_of_isPointed hpoint hplace (isPointed_of_eventually hpoint H),
      fun top i => (hplace top i).2, fun top i => ?_⟩
    obtain ⟨k, -, e⟩ := vertical_of_thicken hcut D (p := ⟨.face top, i⟩) (by simp)
    simp [e]
  · rintro ⟨hA, hplace, hvert⟩
    have E := isPointed_of_isAdmissible hpoint hface hA
    filter_upwards [eventually_isSmall E] with δ ⟨r, h⟩
    exact isEmbedded_thicken h hpoint E (fun top i => ⟨hface top i, hplace top i⟩) hvert

/-- Every ribbon graph of the proof whose strands end at the faces with their framings towards the
viewer is an official one whose coupons are points. -/
theorem exists_toLayout_eq (M : Canon.Skein.RibbonLevel.Layout (toShape Γ))
    (hbot : ∀ i, (M.bottom i).2 = (0, 1)) (htop : ∀ i, (M.top i).2 = (0, 1)) :
    ∃ L : Layout Γ, toLayout L = M ∧ (∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c) ∧
      ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top) := by
  have hv (q : Point) : slabVector (q 2, q 0, q 1 / 2) = q := by
    ext i
    fin_cases i <;> simp [slabVector]
    ring
  have hp (q : Point) : slabPoint (q 2, q 0, (q 1 + 1) / 2) = q := by
    ext i
    fin_cases i <;> simp [slabPoint, slabVector]
    ring
  refine ⟨⟨fun v => ((M.vertex v).1 2, (M.vertex v).1 0, ((M.vertex v).1 1 + 1) / 2),
    fun v => ((M.vertex v).2 2, (M.vertex v).2 0, (M.vertex v).2 1 / 2), fun
      | ⟨.face false, i⟩ => ((M.bottom i).1.2, (M.bottom i).1.1, RibbonGraphB.level false)
      | ⟨.face true, i⟩ => ((M.top i).1.2, (M.top i).1.1, RibbonGraphB.level true)
      | ⟨.base c _, _⟩ => (M.coupon c 2, M.coupon c 0, (M.coupon c 1 + 1) / 2),
    fun c => (M.coupon c 2, M.coupon c 0, (M.coupon c 1 + 1) / 2), 0⟩, ?_, fun _ _ _ => rfl, ?_⟩
  · obtain ⟨v, c, b, t⟩ := M
    simp only [toLayout, hv, hp, Canon.Skein.RibbonLevel.Layout.mk.injEq, true_and]
    exact ⟨funext fun i => Prod.ext rfl (hbot i).symm, funext fun i => Prod.ext rfl (htop i).symm⟩
  · rintro (_ | _) i <;> rfl

end Published2.Links.PolygonalRibbonGraph
