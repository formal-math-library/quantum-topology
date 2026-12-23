/-
A smooth maximum of times, and the gaps between events.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FaceMaps
import Canon.Lemmas.FurtherProofs.SingularCube.Times
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.LinearAlgebra.Ray
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gaps between events

The space of the times of finitely many events has a face at infinity for each way to cut the events
into earlier and later ones.  The distance to this face is the gap between the last of the earlier
and the first of the later events, made smooth.  A large gap does not see the events beyond other
large gaps, and far out there is a large gap.

## Main definitions

* `FurtherProofs.SingularCube.softMax A`: a smooth maximum of the times of the events in `A`.
* `FurtherProofs.SingularCube.gap A B`: the time between the events in `A` and those in `B`.
* `FurtherProofs.SingularCube.IsCut.face`: the shape of a face.

## Main results

* `FurtherProofs.SingularCube.IsCut.faceTime_eq`: the distance to a face is the gap.
* `FurtherProofs.SingularCube.cocompact_le_iSup_comap`: far out one of the gaps is large.
-/

open scoped ContDiff Convolution
open Filter Finset MeasureTheory

noncomputable section

namespace FurtherProofs.SingularCube

variable {E : Type} [Fintype E] {A B C : Finset E}

/-! ## A smooth maximum -/

/-- **A smooth maximum** of the times of the events in `A`: the mean value of the maxima after small
changes of all times. -/
def softMax (A : Finset E) (τ : E → ℝ) : ℝ :=
  let φ : ContDiffBump (0 : E → ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  ∫ y, φ.normed volume y * ⨆ i : A, (τ i - y i)

/-- The bump function of the smooth maximum. -/
private def bump (E : Type) [Fintype E] : ContDiffBump (0 : E → ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The smooth maximum is a convolution. -/
private theorem softMax_eq (A : Finset E) : softMax A =
    ((bump E).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun t => ⨆ i : A, t i) := rfl

private theorem iSup_eq_sup' (hA : A.Nonempty) (t : E → ℝ) : ⨆ i : A, t i = A.sup' hA t := by
  have : Nonempty A := hA.to_subtype
  refine le_antisymm (ciSup_le fun i => le_sup' t i.2) ((sup'_le_iff hA t).2 fun i hi => ?_)
  exact le_ciSup (f := fun i : A => t i) (Set.finite_range _).bddAbove ⟨i, hi⟩

private theorem continuous_iSup (A : Finset E) : Continuous fun t : E → ℝ => ⨆ i : A, t i := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [Real.iSup_of_isEmpty]
    exact continuous_const
  · simp only [iSup_eq_sup' hA]
    exact Continuous.finset_sup'_apply hA fun i _ => continuous_apply i

/-- The smooth maximum is smooth. -/
theorem contDiff_softMax (A : Finset E) : ContDiff ℝ ∞ (softMax A) := by
  rw [softMax_eq]
  exact (bump E).hasCompactSupport_normed.contDiff_convolution_left _ (bump E).contDiff_normed
    (continuous_iSup A).locallyIntegrable

/-- The times on which the smooth maximum depends. -/
private theorem abs_sub_le {x τ : E → ℝ} (hx : x ∈ Metric.ball τ (bump E).rOut) (i : E) :
    |x i - τ i| ≤ 1 / 2 :=
  (dist_le_pi_dist x τ i).trans (Metric.mem_ball.1 hx).le

/-- The smooth maximum is near the maximum. -/
theorem abs_softMax_sub_le (hA : A.Nonempty) (τ : E → ℝ) :
    |softMax A τ - A.sup' hA τ| ≤ 1 / 2 := by
  rw [softMax_eq, ← iSup_eq_sup' hA, ← Real.dist_eq]
  refine (bump E).dist_normed_convolution_le (continuous_iSup A).aestronglyMeasurable fun x hx => ?_
  simp only [iSup_eq_sup' hA]
  have h := abs_sub_le hx
  rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  refine ⟨sup'_le hA _ fun i hi => ?_, sup'_le hA _ fun i hi => ?_⟩
  · linarith [(abs_le.1 (h i)).2, le_sup' τ hi]
  · linarith [(abs_le.1 (h i)).1, le_sup' x hi]

/-- The smooth maximum moves with the times. -/
theorem softMax_eq_add (hA : A.Nonempty) {τ τ' : E → ℝ} {c : ℝ} (h : ∀ i ∈ A, τ i = τ' i + c) :
    softMax A τ = softMax A τ' + c := by
  have h1 : ∀ y : E → ℝ, ⨆ i : A, (τ i - y i) = (⨆ i : A, (τ' i - y i)) + c := fun y => by
    have : Nonempty A := hA.to_subtype
    refine Eq.trans (iSup_congr fun i => ?_)
      ((OrderIso.addRight c).map_ciSup (Set.finite_range fun i : A => τ' i - y i).bddAbove).symm
    rw [h i i.2, OrderIso.addRight_apply, sub_add_eq_add_sub]
  have h2 : Continuous fun y : E → ℝ => ⨆ i : A, (τ' i - y i) :=
    (continuous_iSup A).comp (continuous_const.sub continuous_id)
  have h3 : Integrable fun y => (bump E).normed volume y * ⨆ i : A, (τ' i - y i) :=
    ((bump E).continuous_normed.mul h2).integrable_of_hasCompactSupport
      (bump E).hasCompactSupport_normed.mul_right
  change ∫ y, (bump E).normed volume y * _ = (∫ y, (bump E).normed volume y * _) + c
  simp only [h1, mul_add]
  rw [integral_add h3 ((bump E).integrable_normed.mul_const c), integral_mul_const,
    (bump E).integral_normed, one_mul]

/-! ## Gaps between events -/

/-- The time between the last of the events in `A` and the first of those in `B`, made smooth. -/
def gap (A B : Finset E) (τ : E → ℝ) : ℝ := -softMax B (-τ) - softMax A τ

/-- If the gap is large, the later events are later. -/
theorem add_one_le_of_le_gap {τ : E → ℝ} (h : 2 ≤ gap A B τ) {i j : E} (hi : i ∈ A) (hj : j ∈ B) :
    τ i + 1 ≤ τ j := by
  have h1 := (abs_le.1 (abs_softMax_sub_le ⟨i, hi⟩ τ)).1
  have h2 := (abs_le.1 (abs_softMax_sub_le ⟨j, hj⟩ (-τ))).1
  have h3 := le_sup' τ hi
  have h4 : -τ j ≤ _ := le_sup' (-τ) hj
  rw [gap] at h
  linarith

/-- The gap is at least the distance of the times, up to a constant. -/
theorem sub_sub_one_le_gap (hA : A.Nonempty) (hB : B.Nonempty) {τ : E → ℝ} {x y : ℝ}
    (hx : ∀ i ∈ A, τ i ≤ x) (hy : ∀ i ∈ B, y ≤ τ i) : y - x - 1 ≤ gap A B τ := by
  have h1 := (abs_le.1 (abs_softMax_sub_le hA τ)).2
  have h2 := (abs_le.1 (abs_softMax_sub_le hB (-τ))).2
  have h3 : A.sup' hA τ ≤ x := sup'_le hA τ hx
  have h4 : B.sup' hB (-τ) ≤ -y := sup'_le hB _ fun i hi => neg_le_neg (hy i hi)
  rw [gap]
  linarith

variable [DecidableEq E]

/-- **Much smaller times do not count.** -/
theorem softMax_union (hA : A.Nonempty) {τ : E → ℝ} (h : ∀ i ∈ B, ∃ j ∈ A, τ i + 1 ≤ τ j) :
    softMax (A ∪ B) τ = softMax A τ := by
  change ∫ y, (bump E).normed volume y * _ = ∫ y, (bump E).normed volume y * _
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : (bump E).normed volume y = 0
  · simp only [hy, zero_mul]
  have h1 := abs_sub_le ((bump E).support_normed_eq (μ := volume) ▸ Function.mem_support.2 hy)
  have h2 : (A ∪ B).sup' (hA.mono subset_union_left) (τ - y) = A.sup' hA (τ - y) := by
    refine le_antisymm (sup'_le _ _ fun i hi => ?_) (sup'_mono _ subset_union_left hA)
    rcases mem_union.1 hi with hi | hi
    · exact le_sup' (τ - y) hi
    · obtain ⟨j, hj, hij⟩ := h i hi
      refine le_trans ?_ (le_sup' (τ - y) hj)
      have h3 := abs_le.1 (h1 i)
      have h4 := abs_le.1 (h1 j)
      simp only [Pi.zero_apply, sub_zero, Pi.sub_apply] at h3 h4 ⊢
      linarith [h3.1, h4.2]
  rw [← iSup_eq_sup', ← iSup_eq_sup'] at h2
  exact congrArg _ h2

/-- Events much later than both parts do not count. -/
theorem gap_union_right (hB : B.Nonempty) {D : Finset E} {τ : E → ℝ}
    (h : 2 ≤ gap (A ∪ B) D τ) : gap A (B ∪ D) τ = gap A B τ := by
  obtain ⟨j, hj⟩ := hB
  rw [gap, gap, softMax_union ⟨j, hj⟩ fun i hi => ⟨j, hj, ?_⟩]
  have h1 := add_one_le_of_le_gap h (mem_union_right A hj) hi
  simp only [Pi.neg_apply]
  linarith

/-- Events much earlier than both parts do not count. -/
theorem gap_union_left (hB : B.Nonempty) {D : Finset E} {τ : E → ℝ}
    (h : 2 ≤ gap A (B ∪ D) τ) : gap (A ∪ B) D τ = gap B D τ := by
  obtain ⟨j, hj⟩ := hB
  rw [gap, gap, union_comm, softMax_union ⟨j, hj⟩ fun i hi =>
    ⟨j, hj, add_one_le_of_le_gap h hi (mem_union_left D hj)⟩]

namespace IsCut

variable (h : IsCut A B C)
include h

/-- The shape of the face at which the events in `B` are much later than those in `A`. -/
def face (_ : IsCut A B C) (x : Times A × Times B) : ℝ := softMax A x.1.1 + softMax B (-x.2.1)

theorem contDiff_face : ContDiff ℝ ∞ h.face :=
  ((contDiff_softMax A).comp ((Times A).subtypeL.contDiff.comp contDiff_fst)).add
    ((contDiff_softMax B).comp ((Times B).subtypeL.contDiff.comp contDiff_snd).neg)

/-- **The distance to the face** is the gap. -/
theorem faceTime_eq (τ : Times C) : faceTime h.equiv h.face τ = gap A B τ.1 := by
  have h1 : softMax A (part A τ.1).1 = softMax A τ.1 + -mean A τ.1 :=
    softMax_eq_add h.nonempty_left fun i hi => by rw [part_apply_of_mem _ hi, sub_eq_add_neg]
  have h2 : softMax B (-(part B τ.1).1) = softMax B (-τ.1) + mean B τ.1 :=
    softMax_eq_add h.nonempty_right fun i hi => by
      rw [Pi.neg_apply, Pi.neg_apply, part_apply_of_mem _ hi]
      ring
  rw [faceTime, equiv_symm_apply, face, h1, h2, gap]
  ring

/-- The times that differ in the distance of both parts only. -/
theorem exists_equiv_eq : ∃ a, (∀ i ∈ A, (h.equiv (0, 1)).1 i = a) ∧
    ∀ i ∈ B, (h.equiv (0, 1)).1 i = a + 1 := by
  set τ := h.equiv (0, 1)
  have h1 : h.equiv.symm τ = (0, 1) := h.equiv.symm_apply_apply _
  rw [equiv_symm_apply, Prod.mk.injEq, Prod.mk_eq_zero] at h1
  refine ⟨mean A τ.1, fun i hi => ?_, fun i hi => ?_⟩
  · have h2 := part_apply_of_mem τ.1 hi
    rw [h1.1.1] at h2
    exact (sub_eq_zero.1 h2.symm)
  · have h2 := part_apply_of_mem τ.1 hi
    rw [h1.1.2] at h2
    rw [← h1.2, add_sub_cancel]
    exact (sub_eq_zero.1 h2.symm)

theorem not_sameRay {A' B' : Finset E} (h' : IsCut A' B' C) (hA : A ≠ A') :
    ¬SameRay ℝ (h.equiv (0, 1)) (h'.equiv (0, 1)) := by
  have key : ∀ {A B A' B' : Finset E} (h : IsCut A B C) (h' : IsCut A' B' C) {r r' : ℝ}, 0 < r →
      0 < r' → r • h.equiv (0, 1) = r' • h'.equiv (0, 1) → A ⊆ A' := by
    intro A B A' B' h h' r r' hr hr' heq i hi
    by_contra hi'
    obtain ⟨a, h1, h2⟩ := h.exists_equiv_eq
    obtain ⟨a', h1', h2'⟩ := h'.exists_equiv_eq
    have h3 : ∀ i, r * (h.equiv (0, 1)).1 i = r' * (h'.equiv (0, 1)).1 i := fun i =>
      congrFun (congrArg Subtype.val heq) i
    have h4 : i ∈ B' := (mem_union.1 (h'.union_eq.trans h.union_eq.symm ▸
      mem_union_left B hi)).resolve_left hi'
    obtain ⟨j, hj⟩ := h'.nonempty_left
    have h5 := h3 i
    have h6 := h3 j
    rw [h1 i hi, h2' i h4] at h5
    rw [h1' j hj] at h6
    rcases mem_union.1 (h.union_eq.trans h'.union_eq.symm ▸ mem_union_left B' hj) with hj | hj
    · rw [h1 j hj] at h6
      linarith
    · rw [h2 j hj] at h6
      linarith
  have hne : ∀ {A B : Finset E} (h : IsCut A B C), h.equiv (0, 1) ≠ 0 := fun h h0 => by
    simpa using congrArg Prod.snd (h.equiv.map_eq_zero_iff.1 h0)
  intro hs
  obtain ⟨r, r', hr, hr', heq⟩ := hs.exists_pos (hne h) (hne h')
  exact hA (subset_antisymm (key h h' hr hr' heq) (key h' h hr' hr heq.symm))

end IsCut

/-- If all gaps are small, the times are close to each other. -/
theorem le_add_of_forall_gap_le {τ : E → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ A B, IsCut A B C → gap A B τ ≤ r) {i j : E} (hi : i ∈ C) (hj : j ∈ C) :
    τ j ≤ τ i + C.card * (r + 2) := by
  by_contra! hc
  suffices hk : ∀ k : ℕ, τ i + k * (r + 2) < τ j → k < #{l ∈ C | τ l ≤ τ i + k * (r + 2)} from
    (hk _ hc).not_ge (card_le_card (filter_subset _ _))
  intro k
  induction k with
  | zero => exact fun _ => card_pos.2 ⟨i, by simp [hi]⟩
  | succ k hk =>
    intro hlt
    push_cast at hlt ⊢
    have h1 : τ i + k * (r + 2) < τ j := by linarith
    have hs : {l ∈ C | τ l ≤ τ i + k * (r + 2)} ⊆ {l ∈ C | τ l ≤ τ i + (k + 1) * (r + 2)} :=
      monotone_filter_right C fun l _ hl => by linarith
    refine (Nat.succ_le_of_lt (hk h1)).trans_lt (card_lt_card
      ((ssubset_iff_of_subset hs).2 (by_contra fun hno => ?_)))
    push Not at hno
    have h2 : IsCut {l ∈ C | τ l ≤ τ i + k * (r + 2)} {l ∈ C | ¬τ l ≤ τ i + k * (r + 2)} C :=
      ⟨⟨i, by simp only [mem_filter]; exact ⟨hi, by nlinarith [k.cast_nonneg (α := ℝ)]⟩⟩,
        ⟨j, by simp only [mem_filter]; exact ⟨hj, h1.not_ge⟩⟩, disjoint_filter_filter_not _ _ _,
        filter_union_filter_not_eq _ _⟩
    have h3 := sub_sub_one_le_gap h2.nonempty_left h2.nonempty_right (τ := τ)
      (x := τ i + k * (r + 2)) (y := τ i + (k + 1) * (r + 2)) (fun l hl => (mem_filter.1 hl).2)
      fun l hl => by
        by_contra! hl'
        exact (mem_filter.1 hl).2
          (mem_filter.1 (hno l (mem_filter.2 ⟨(mem_filter.1 hl).1, hl'.le⟩))).2
    linarith [h _ _ h2]

/-- **Far out one of the gaps is large.** -/
theorem cocompact_le_iSup_comap (C : Finset E) : cocompact (Times C) ≤
    ⨆ p : {p : Finset E × Finset E // IsCut p.1 p.2 C},
      comap (fun τ => gap p.1.1 p.1.2 τ.1) atTop := by
  intro s hs
  have h1 : ∀ p : {p : Finset E × Finset E // IsCut p.1 p.2 C}, ∃ r, ∀ τ : Times C,
      r ≤ gap p.1.1 p.1.2 τ.1 → τ ∈ s := fun p => by
    obtain ⟨t, ht, hts⟩ := mem_comap.1 (mem_iSup.1 hs p)
    obtain ⟨r, hr⟩ := mem_atTop_sets.1 ht
    exact ⟨r, fun τ hτ => hts (hr _ hτ)⟩
  choose r hr using h1
  obtain ⟨b, hb⟩ := (Set.finite_range r).bddAbove
  have : ProperSpace (Times C) := FiniteDimensional.proper ℝ _
  refine mem_cocompact.2 ⟨Metric.closedBall 0 (C.card * (max b 0 + 2)), isCompact_closedBall _ _,
    fun τ hτ => by_contra fun hτs => hτ ?_⟩
  have h2 : ∀ A B, IsCut A B C → gap A B τ.1 ≤ max b 0 := fun A B h => by
    by_contra! hc
    exact hτs (hr ⟨(A, B), h⟩ τ ((hb ⟨_, rfl⟩).trans ((le_max_left _ _).trans hc.le)))
  have h3 : ∀ {i j}, i ∈ C → j ∈ C → τ.1 j ≤ τ.1 i + C.card * (max b 0 + 2) := fun hi hj =>
    le_add_of_forall_gap_le (le_max_right _ _) h2 hi hj
  have h4 : ∑ i ∈ C, τ.1 i = 0 :=
    (sum_subset (subset_univ C) fun i _ hi => τ.2.1 i hi).trans τ.2.2
  rw [mem_closedBall_zero_iff, Submodule.coe_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  by_cases hi : i ∈ C
  · obtain ⟨j, hj, hj0⟩ := exists_le_of_sum_le ⟨i, hi⟩ (f := τ.1) (g := 0) (by simp [h4])
    obtain ⟨l, hl, hl0⟩ := exists_le_of_sum_le ⟨i, hi⟩ (f := 0) (g := τ.1) (by simp [h4])
    have h5 := h3 hj hi
    have h6 := h3 hi hl
    simp only [Pi.zero_apply] at hj0 hl0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [τ.2.1 i hi, norm_zero]
    positivity

end FurtherProofs.SingularCube
