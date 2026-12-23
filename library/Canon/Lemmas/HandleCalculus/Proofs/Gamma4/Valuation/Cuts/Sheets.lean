/-
The sheets of a ball and of the upper ball of a cut, read in the chart of the cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutSides
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Tangency

/-!
# Sheets beside a cut

In the chart of a cut the circle is the unit circle at height zero and no other level is at a
height up to `10`. The sheet of the ball through the upper collar becomes, with the part below
height `2` replaced by the cap, a sheet of the upper ball; every other sheet on the upper side is
a sheet of both, and the upper ball is straight.

## Main results

* `HandleCalculus.Gamma4.IsHalf`
* `HandleCalculus.Gamma4.IsHalf.isStraight`
* `HandleCalculus.Gamma4.IsHalf.sheet_top`, `HandleCalculus.Gamma4.IsHalf.sheet_other`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capBelow capProfile cutBox)

/-- The left part of a connected union of two closed sets with connected intersection is
connected. -/
theorem isPreconnected_inter_left {K P D : Set (ℂ × ℝ)} (hK : IsPreconnected K) (hP : IsClosed P)
    (hD : IsClosed D) (hsub : K ⊆ P ∪ D) (hi : IsPreconnected (K ∩ (P ∩ D))) :
    IsPreconnected (K ∩ P) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hne hne'
  by_contra hno
  have key : ∀ t t', IsClosed t → IsClosed t' → K ∩ P ⊆ t ∪ t' → (K ∩ P ∩ t').Nonempty →
      (K ∩ P ∩ t).Nonempty → ¬ (K ∩ P ∩ (t ∩ t')).Nonempty → ¬ K ∩ (P ∩ D) ⊆ t := by
    rintro t t' ht ht' hcov ⟨p, ⟨hpK, hpP⟩, hpt'⟩ ⟨q, ⟨hqK, hqP⟩, hqt⟩ hno hsubt
    obtain ⟨r, hrK, ⟨hrP, hrt'⟩, hr⟩ := isPreconnected_closed_iff.1 hK (P ∩ t') (P ∩ t ∪ D)
      (hP.inter ht') ((hP.inter ht).union hD)
      (fun r hr => (hsub hr).elim (fun h => (hcov ⟨hr, h⟩).symm.imp (fun h' => ⟨h, h'⟩)
        fun h' => Or.inl ⟨h, h'⟩) fun h => Or.inr (Or.inr h))
      ⟨p, hpK, hpP, hpt'⟩ ⟨q, hqK, Or.inl ⟨hqP, hqt⟩⟩
    exact hno ⟨r, ⟨hrK, hrP⟩, hr.elim (·.2) fun h => hsubt ⟨hrK, hrP, h⟩, hrt'⟩
  by_cases h : (K ∩ (P ∩ D) ∩ t').Nonempty
  · refine key t' t ht' ht (by rwa [union_comm]) hne hne' (by rwa [inter_comm t' t]) fun p hp => ?_
    refine (hcov ⟨hp.1, hp.2.1⟩).resolve_left fun hpt => hno ?_
    obtain ⟨q, hq, hqt, hqt'⟩ := isPreconnected_closed_iff.1 hi t t' ht ht'
      (fun q hq => hcov ⟨hq.1, hq.2.1⟩) ⟨p, hp, hpt⟩ h
    exact ⟨q, ⟨hq.1, hq.2.1⟩, hqt, hqt'⟩
  · exact key t t' ht ht' hcov hne' hne hno fun p hp =>
      (hcov ⟨hp.1, hp.2.1⟩).resolve_right fun hpt => h ⟨p, hp, hpt⟩

/-- The cap below height two is connected. -/
theorem isPreconnected_capBelow : IsPreconnected (capBelow 2) := by
  have h : capBelow 2 = (fun q : ℂ × ℝ => (Real.sqrt (capProfile (2 - q.2)) • q.1, q.2)) ''
      (sphere 0 1 ×ˢ Icc 1 2) := by
    ext ⟨x, z⟩
    constructor
    · intro hp
      have hz : z ∈ Icc (1 : ℝ) 2 := by
        have := (Canon.Alexander.mem_capBelow_bounds hp).1
        norm_num at this
        exact this
      have he : Real.sqrt (capProfile (2 - z)) = ‖x‖ := by
        rw [← hp.2, Real.sqrt_sq (norm_nonneg _)]
      rcases eq_or_ne x 0 with rfl | hx
      · exact ⟨(1, z), ⟨by simp, hz⟩, by simp [he]⟩
      · refine ⟨(‖x‖⁻¹ • x, z), ⟨by simp [hx], hz⟩, ?_⟩
        simp only [he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    · rintro ⟨⟨y, z'⟩, ⟨hy, hz⟩, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨hz.2, ?_⟩
      have h0 : 0 ≤ capProfile (2 - z') := by
        rw [Canon.Alexander.capProfile_eq_mul]
        exact mul_nonneg (by linarith [hz.1]) (Canon.Alexander.capFactor_pos _).le
      simp [mem_sphere_zero_iff_norm.1 hy, Real.sq_sqrt h0]
  rw [h]
  exact ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0
    zero_le_one).isPreconnected.prod isPreconnected_Icc).image _
    ((((Canon.Alexander.contDiff_capProfile.continuous.comp (continuous_const.sub
      continuous_snd)).sqrt).smul continuous_fst).prodMk continuous_snd).continuousOn

/-- The two sides of a cut and the upper ball, read in the chart of the cut. -/
structure IsHalf (A : Finset ℝ) (B B₂ : Set (ℂ × ℝ)) (κ : ℝ) (P Q : Set (ℂ × ℝ)) : Prop where
  isBall : IsBall B
  isBall₂ : IsBall B₂
  pos : 0 < κ
  zero_mem : (0 : ℝ) ∈ A
  gap : ∀ a ∈ A, a ≠ 0 → 10 < |a|
  isClosed_upper : IsClosed P
  isClosed_lower : IsClosed Q
  disjoint : Disjoint P Q
  isPreconnected_upper : IsPreconnected P
  upper_inter_box : P ∩ cutBox κ = cylinder (Icc 2 5)
  lower_inter_box : Q ∩ cutBox κ = cylinder (Icc (-5) (-2))
  frontier_eq : frontier B = P ∪ cylinder (Icc (-2) 2) ∪ Q
  frontier_eq₂ : frontier B₂ = P ∪ capBelow 2

/-- The point where the cap meets the upper side. -/
def rimPoint : ℂ × ℝ := (1, 2)

namespace IsHalf

variable {A : Finset ℝ} {B B₂ : Set (ℂ × ℝ)} {κ : ℝ} {P Q : Set (ℂ × ℝ)}

/-- No level is near the cut. -/
theorem notMem (h : IsHalf A B B₂ κ P Q) {z : ℝ} (h0 : z ≠ 0) (h10 : |z| ≤ 10) : z ∉ A :=
  fun hz => (h.gap z hz h0).not_ge h10

/-- The upper side is on both boundaries. -/
theorem upper_subset (h : IsHalf A B B₂ κ P Q) : P ⊆ frontier B ∩ frontier B₂ := fun _ hp =>
  ⟨h.frontier_eq ▸ Or.inl (Or.inl hp), h.frontier_eq₂ ▸ Or.inl hp⟩

/-- The upper side in the box. -/
theorem mem_upper_box (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ} (hp : p ∈ P) (h1 : ‖p.1‖ ≤ 1 + κ)
    (h2 : p.2 ∈ Icc (-5) 5) : ‖p.1‖ = 1 ∧ p.2 ∈ Icc 2 5 :=
  h.upper_inter_box.subset ⟨hp, mem_closedBall_zero_iff.2 h1, h2⟩

/-- The wall in the box belongs to the boundary. -/
theorem cylinder_subset (h : IsHalf A B B₂ κ P Q) : cylinder (Icc (-5) 5) ⊆ frontier B :=
  fun p hp => by
  rw [h.frontier_eq]
  rcases le_total p.2 (-2) with h3 | h3
  · exact Or.inr (h.lower_inter_box.symm.subset ⟨hp.1, hp.2.1, h3⟩).1
  rcases le_total p.2 2 with h4 | h4
  · exact Or.inl (Or.inr ⟨hp.1, h3, h4⟩)
  · exact Or.inl (Or.inl (h.upper_inter_box.symm.subset ⟨hp.1, h4, hp.2.2⟩).1)

/-- The boundary in the box is the wall. -/
theorem mem_box (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ} (hp : p ∈ frontier B)
    (h1 : ‖p.1‖ ≤ 1 + κ) (h2 : p.2 ∈ Icc (-5) 5) : ‖p.1‖ = 1 := by
  rcases h.frontier_eq.subset hp with (hp | hp) | hp
  · exact (h.mem_upper_box hp h1 h2).1
  · exact hp.1
  · exact (h.lower_inter_box.subset ⟨hp, mem_closedBall_zero_iff.2 h1, h2⟩ :
      p ∈ cylinder (Icc (-5) (-2))).1

/-- The upper side meets the cap in the rim. -/
theorem upper_inter_capBelow (h : IsHalf A B B₂ κ P Q) :
    P ∩ capBelow 2 = cylinder (Icc 2 2) := by
  refine Subset.antisymm (fun p ⟨hp, hc⟩ => ?_) fun p ⟨h1, h2, h2'⟩ => ?_
  · obtain ⟨hz, hn⟩ := Canon.Alexander.mem_capBelow_bounds hc
    obtain ⟨h1, h2⟩ := h.mem_upper_box hp (by linarith [h.pos])
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ⟨h1, h2.1, hz.2⟩
  · refine ⟨(h.upper_inter_box.symm.subset ⟨h1, h2, h2'.trans (by norm_num)⟩).1, h2', ?_⟩
    rw [h1, Canon.Alexander.capProfile_of_nonpos (sub_nonpos.2 h2), one_pow]

/-- Vertical segments of the boundary off the middle of the wall stay on the upper side. -/
theorem segment_subset (h : IsHalf A B B₂ κ P Q) {x : ℂ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hsub : ∀ z ∈ J, (x, z) ∈ frontier B) (hmid : ‖x‖ = 1 → ∀ z ∈ J, z ∉ Ico (-2) 2) {z : ℝ}
    (hz : z ∈ J) (hzP : (x, z) ∈ P) : ∀ z' ∈ J, (x, z') ∈ P := by
  have hpre : IsPreconnected ({x} ×ˢ J) := isPreconnected_singleton.prod hJ
  rcases Cut.subset_or_subset_of_isClosed hpre h.isClosed_upper h.isClosed_lower h.disjoint
    (fun ⟨y, z'⟩ ⟨(hy : y = x), (hz' : z' ∈ J)⟩ => by
      subst hy
      rcases h.frontier_eq.subset (hsub z' hz') with (h' | ⟨h1, h2, h2'⟩) | h'
      · exact Or.inl h'
      · refine Or.inl ?_
        have : z' = 2 := le_antisymm h2' (not_lt.1 fun hlt => hmid h1 z' hz' ⟨h2, hlt⟩)
        exact (h.upper_inter_box.symm.subset ⟨h1, by linarith, by linarith⟩).1
      · exact Or.inr h') with hs | hs
  · exact fun z' hz' => hs ⟨mem_singleton x, hz'⟩
  · exact absurd (hs ⟨mem_singleton x, hz⟩) (disjoint_left.1 h.disjoint hzP)

/-- **The upper ball is straight.** -/
theorem isStraight (h : IsHalf A B B₂ κ P Q) (hs : IsStraight A B) : IsStraight A B₂ := by
  obtain ⟨w, hw, hA⟩ := hs
  refine ⟨min w (1 / 2), lt_min hw (by norm_num), fun a ha x z hz => ?_⟩
  have hzw := hz.trans (min_le_left _ _)
  have hz2 := hz.trans (min_le_right _ _)
  have hfar : ∀ t, |t - a| ≤ 1 / 2 → t ∈ Icc (-5) 5 → a = 0 := fun t ht ht5 => by
    by_contra h0
    linarith [h.gap a ha h0, abs_sub_abs_le_abs_sub a t, abs_sub_comm a t, abs_le.2 ht5]
  have hcap : ∀ t, |t - a| ≤ 1 / 2 → (x, t) ∈ frontier B₂ → (x, t) ∈ P := fun t ht hm => by
    refine (h.frontier_eq₂.subset hm).resolve_right fun hc => ?_
    obtain ⟨hz1, -⟩ := Canon.Alexander.mem_capBelow_bounds hc
    norm_num at hz1
    obtain rfl := hfar t ht ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
    rw [sub_zero] at ht
    linarith [le_abs_self t, hz1.1]
  have hmove : ∀ t t', |t - a| ≤ min w (1 / 2) → |t' - a| ≤ min w (1 / 2) →
      (x, t) ∈ P → (x, t') ∈ P := fun t t' ht ht' hm => by
    refine h.segment_subset (J := Icc (a - min w (1 / 2)) (a + min w (1 / 2))) isPreconnected_Icc
      (fun r hr => (hA a ha x r ((abs_sub_le_iff.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩).trans
        (min_le_left _ _))).2 ((hA a ha x t (ht.trans (min_le_left _ _))).1 (h.upper_subset hm).1))
      (fun hx r hr hr2 => ?_) (z := t)
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩ hm t'
      ⟨by linarith [(abs_le.1 ht').1], by linarith [(abs_le.1 ht').2]⟩
    have hm2 := min_le_right w (1 / 2)
    obtain rfl := hfar r (abs_sub_le_iff.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      ⟨by linarith [hr2.1], by linarith [hr2.2]⟩
    rw [sub_zero] at ht
    obtain ⟨h1, h2⟩ := h.mem_upper_box hm (by rw [hx]; linarith [h.pos])
      ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
    linarith [h2.1, (abs_le.1 ht).2]
  have ha0 : |a - a| ≤ min w (1 / 2) := by simp [hw.le]
  exact ⟨fun hm => (h.upper_subset (hmove z a hz ha0 (hcap z hz2 hm))).2,
    fun hm => (h.upper_subset (hmove a z ha0 hz (hcap a (by simp) hm))).2⟩

/-- The rim point is on the sheet through it, for both balls, and off the levels. -/
theorem rimPoint_mem (h : IsHalf A B B₂ κ P Q) :
    rimPoint ∈ P ∧ rimPoint ∈ capBelow 2 ∧ rimPoint.2 ∉ A := by
  have hm : rimPoint ∈ cylinder (Icc 2 2) := ⟨by simp [rimPoint], by simp [rimPoint]⟩
  exact ⟨(h.upper_inter_capBelow.symm.subset hm).1, (h.upper_inter_capBelow.symm.subset hm).2,
    h.notMem (by norm_num [rimPoint]) (by norm_num [rimPoint])⟩

/-- The upper collar is in the sheet through the rim. -/
theorem collar_subset (h : IsHalf A B B₂ κ P Q) :
    cylinder (Ioc 0 5) ⊆ sheet A B rimPoint :=
  (isConnected_cylinder (convex_Ioc _ _) (nonempty_Ioc.2 (by norm_num))).isPreconnected
    |>.subset_connectedComponentIn ⟨by simp [rimPoint], by norm_num [rimPoint]⟩ fun p hp =>
      ⟨h.cylinder_subset ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩, h.notMem hp.2.1.ne'
        (abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)⟩

/-- The sheet through the rim is above the level and consists of upper side and collar. -/
theorem sheet_top_subset (h : IsHalf A B B₂ κ P Q) {p : ℂ × ℝ} (hp : p ∈ sheet A B rimPoint) :
    0 < p.2 ∧ (p ∈ P ∨ p ∈ cylinder (Icc 0 2)) := by
  have hpos : ∀ q ∈ sheet A B rimPoint, 0 < q.2 := fun q hq => not_le.1 fun hle =>
    notMem_uIcc_of_mem_sheet hq (mem_uIcc.2 (Or.inr ⟨hle, by norm_num [rimPoint]⟩)) h.zero_mem
  refine ⟨hpos p hp, ?_⟩
  have hD : IsClosed (P ∪ cylinder (Icc 0 2)) :=
    h.isClosed_upper.union (isCompact_cylinder 0 2).isClosed
  have hd : Disjoint (P ∪ cylinder (Icc 0 2)) Q := disjoint_union_left.2 ⟨h.disjoint,
    disjoint_left.2 fun q hq hQ => by
      have := h.lower_inter_box.subset ⟨hQ, cylinder_subset_cutBox h.pos.le
        (Icc_subset_Icc (by norm_num) (by norm_num)) hq⟩
      linarith [hq.2.1, this.2.2]⟩
  have hT : IsPreconnected (sheet A B rimPoint) := isPreconnected_connectedComponentIn
  rcases Cut.subset_or_subset_of_isClosed hT hD h.isClosed_lower
    hd (fun q hq => by
      rcases h.frontier_eq.subset (connectedComponentIn_subset _ _ hq).1 with (h' | h') | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inl (Or.inr ⟨h'.1, (hpos q hq).le, h'.2.2⟩)
      · exact Or.inr h') with hs | hs
  · exact hs hp
  · exact absurd (hs (mem_connectedComponentIn ⟨(h.upper_subset h.rimPoint_mem.1).1,
      h.rimPoint_mem.2.2⟩)) (disjoint_left.1 h.disjoint h.rimPoint_mem.1)

/-- **The capped sheet.** -/
theorem sheet_top (h : IsHalf A B B₂ κ P Q) :
    sheet A B₂ rimPoint = sheet A B rimPoint ∩ P ∪ capBelow 2 := by
  obtain ⟨hrP, hrC, hrA⟩ := h.rimPoint_mem
  have hcap : capBelow 2 ⊆ sheet A B₂ rimPoint :=
    isPreconnected_capBelow.subset_connectedComponentIn hrC fun p hp =>
      ⟨h.frontier_eq₂ ▸ Or.inr hp, h.notMem
        (by linarith [(Canon.Alexander.mem_capBelow_bounds hp).1.1])
        (abs_le.2 ⟨by linarith [(Canon.Alexander.mem_capBelow_bounds hp).1.1],
          by linarith [(Canon.Alexander.mem_capBelow_bounds hp).1.2]⟩)⟩
  have hrim : ∀ K : Set (ℂ × ℝ), cylinder (Icc 2 2) ⊆ K →
      IsPreconnected (K ∩ cylinder (Icc 2 2)) := fun K hK => by
    rw [inter_eq_right.2 hK]
    exact (isConnected_cylinder (convex_Icc _ _) (nonempty_Icc.2 le_rfl)).isPreconnected
  refine Subset.antisymm (fun p hp => ?_) (union_subset ?_ hcap)
  · rcases h.frontier_eq₂.subset (connectedComponentIn_subset _ _ hp).1 with hp' | hp'
    · refine Or.inl ⟨?_, hp'⟩
      have hT : IsPreconnected (sheet A B₂ rimPoint) := isPreconnected_connectedComponentIn
      have hpre : IsPreconnected (sheet A B₂ rimPoint ∩ P) :=
        isPreconnected_inter_left hT h.isClosed_upper
          (Canon.Alexander.Slicing.isCompact_capBelow 2).isClosed
          (fun q hq => h.frontier_eq₂.subset (connectedComponentIn_subset _ _ hq).1)
          (by rw [h.upper_inter_capBelow]
              exact hrim _ fun q hq => hcap (h.upper_inter_capBelow.symm.subset hq).2)
      exact hpre.subset_connectedComponentIn (x := rimPoint) (F := frontier B ∩ {q | q.2 ∉ A})
        ⟨hcap hrC, hrP⟩
        (fun q hq => ⟨(h.upper_subset hq.2).1, (connectedComponentIn_subset _ _ hq.1).2⟩)
        ⟨hp, hp'⟩
    · exact Or.inr hp'
  · have hi : P ∩ cylinder (Icc 0 2) = cylinder (Icc 2 2) := by
      refine Subset.antisymm (fun q ⟨hq, h1, h2⟩ => ⟨h1, (h.mem_upper_box hq
        (by rw [h1]; linarith [h.pos]) ⟨by linarith [h2.1], by linarith [h2.2]⟩).2.1, h2.2⟩)
        fun q hq => ⟨(h.upper_inter_capBelow.symm.subset hq).1, hq.1, by linarith [hq.2.1], hq.2.2⟩
    have hT : IsPreconnected (sheet A B rimPoint) := isPreconnected_connectedComponentIn
    have hpre : IsPreconnected (sheet A B rimPoint ∩ P) :=
      isPreconnected_inter_left hT h.isClosed_upper
        (isCompact_cylinder 0 2).isClosed (fun q hq => (h.sheet_top_subset hq).2)
        (by rw [hi]
            exact hrim _ fun q hq => h.collar_subset ⟨hq.1, by linarith [hq.2.1],
              by linarith [hq.2.2]⟩)
    exact hpre.subset_connectedComponentIn (x := rimPoint) ⟨h.collar_subset ⟨by simp [rimPoint],
        by norm_num [rimPoint]⟩, hrP⟩
      fun q hq => ⟨(h.upper_subset hq.2).2, (connectedComponentIn_subset _ _ hq.1).2⟩

/-- **The other sheets on the upper side.** -/
theorem sheet_other (h : IsHalf A B B₂ κ P Q) {x : ℂ × ℝ} (hx : x ∈ P) (hxA : x.2 ∉ A)
    (hne : x ∉ sheet A B rimPoint) : sheet A B₂ x = sheet A B x ∧ sheet A B x ⊆ P := by
  have hP₂ : sheet A B x ⊆ P := by
    have hd : ∀ p ∈ sheet A B x, p ∉ cylinder (Icc 2 2) := fun p hp hm => by
      refine hne ?_
      unfold sheet at hp ⊢
      rw [connectedComponentIn_eq (h.collar_subset ⟨hm.1, by linarith [hm.2.1],
        by linarith [hm.2.2]⟩), ← connectedComponentIn_eq hp]
      exact mem_connectedComponentIn ⟨(h.upper_subset hx).1, hxA⟩
    intro p hp
    by_contra hpP
    have hD : IsClosed (cylinder (Icc (-2) 2) ∪ Q) :=
      (isCompact_cylinder _ _).isClosed.union h.isClosed_lower
    have hcov : sheet A B x ⊆ P ∪ (cylinder (Icc (-2) 2) ∪ Q) := fun q hq => by
      rw [← union_assoc, ← h.frontier_eq]
      exact (connectedComponentIn_subset _ _ hq).1
    obtain ⟨q, hq, hqP, hqD | hqD⟩ := isPreconnected_closed_iff.1
      isPreconnected_connectedComponentIn P _ h.isClosed_upper hD hcov
      ⟨x, mem_connectedComponentIn ⟨(h.upper_subset hx).1, hxA⟩, hx⟩
      ⟨p, hp, (hcov hp).resolve_left hpP⟩
    · exact hd q hq ⟨hqD.1, (h.mem_upper_box hqP (by rw [hqD.1]; linarith [h.pos])
        ⟨by linarith [hqD.2.1], by linarith [hqD.2.2]⟩).2.1, hqD.2.2⟩
    · exact disjoint_left.1 h.disjoint hqP hqD
  refine ⟨Subset.antisymm ?_ ?_, hP₂⟩
  · have hsub : sheet A B₂ x ⊆ P := fun p hp =>
      (h.frontier_eq₂.subset (connectedComponentIn_subset _ _ hp).1).resolve_right fun hc => by
        have hxT : x ∈ sheet A B₂ rimPoint := by
          have hpT : p ∈ sheet A B₂ rimPoint := h.sheet_top ▸ Or.inr hc
          unfold sheet at hp hpT ⊢
          rw [connectedComponentIn_eq hpT, ← connectedComponentIn_eq hp]
          exact mem_connectedComponentIn ⟨(h.upper_subset hx).2, hxA⟩
        rw [h.sheet_top] at hxT
        rcases hxT with hT | hT
        · exact hne hT.1
        · have hr := h.upper_inter_capBelow.subset ⟨hx, hT⟩
          exact hne (h.collar_subset ⟨hr.1, by linarith [hr.2.1], by linarith [hr.2.2]⟩)
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨(h.upper_subset hx).2, hxA⟩)
      fun p hp => ⟨(h.upper_subset (hsub hp)).1, (connectedComponentIn_subset _ _ hp).2⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn ⟨(h.upper_subset hx).1, hxA⟩)
      fun p hp => ⟨(h.upper_subset (hP₂ hp)).2, (connectedComponentIn_subset _ _ hp).2⟩

end IsHalf

end HandleCalculus.Gamma4

end
