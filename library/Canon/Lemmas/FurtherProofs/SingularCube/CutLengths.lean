/-
The lengths of the long cylinders between events.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Gaps
import Mathlib.Algebra.Order.Group.CompleteLattice

/-!
# The lengths of cuts

The times of finitely many events are the sums of the lengths of the cuts between them: for each way
to cut the events into earlier and later ones there is a length, made smooth, which is not negative.
A large gap is a length.  The lengths before and after a large gap depend only on the events there.

## Main definition

* `FurtherProofs.SingularCube.cutLength A B`: the length of a cut.

## Main results

* `FurtherProofs.SingularCube.cutLength_eq_gap`: large lengths are gaps.
* `FurtherProofs.SingularCube.sum_cutLength`: **the times are sums of lengths**.
-/

open scoped ContDiff
open Finset MeasureTheory

noncomputable section

namespace FurtherProofs.SingularCube

variable {E : Type} {A B C D : Finset E} {τ : E → ℝ}

/-! ## The extrema of finitely many times -/

private theorem continuous_iSup (A : Finset E) : Continuous fun t : E → ℝ => ⨆ i : A, t i := by
  cases isEmpty_or_nonempty A
  · simp only [Real.iSup_of_isEmpty]
    exact continuous_const
  · simp only [← sup'_univ_eq_ciSup]
    exact Continuous.finset_sup'_apply _ fun i _ => continuous_apply _

private theorem iInf_eq (A : Finset E) (t : E → ℝ) : ⨅ i : A, t i = -⨆ i : A, (-t) i := by
  rw [iInf, Real.sInf_def]
  congr 2
  ext x
  simp [neg_eq_iff_eq_neg]

private theorem continuous_iInf (A : Finset E) : Continuous fun t : E → ℝ => ⨅ i : A, t i := by
  simp only [iInf_eq A]
  exact ((continuous_iSup A).comp continuous_neg).neg

private theorem apply_le_iSup {i : E} (hi : i ∈ A) (t : E → ℝ) : t i ≤ ⨆ i : A, t i :=
  le_ciSup (f := fun i : A => t i) (Set.finite_range _).bddAbove ⟨i, hi⟩

private theorem iInf_le_apply {i : E} (hi : i ∈ A) (t : E → ℝ) : ⨅ i : A, t i ≤ t i :=
  ciInf_le (f := fun i : A => t i) (Set.finite_range _).bddBelow ⟨i, hi⟩

private theorem iSup_union [DecidableEq E] (hA : A.Nonempty) {t : E → ℝ}
    (h : ∀ i ∈ B, ∃ j ∈ A, t i ≤ t j) : ⨆ i : ↥(A ∪ B), t i = ⨆ i : A, t i := by
  have := hA.to_subtype
  have := (hA.mono (subset_union_left (s₂ := B))).to_subtype
  refine le_antisymm (ciSup_le fun i => ?_) (ciSup_le fun i =>
    apply_le_iSup (mem_union_left B i.2) t)
  rcases mem_union.1 i.2 with hi | hi
  · exact apply_le_iSup hi t
  · obtain ⟨j, hj, h1⟩ := h i hi
    exact h1.trans (apply_le_iSup hj t)

private theorem iSup_eq_add (hA : A.Nonempty) {t t' : E → ℝ} {c : ℝ}
    (h : ∀ i ∈ A, t i = t' i + c) : ⨆ i : A, t i = (⨆ i : A, t' i) + c := by
  have := hA.to_subtype
  rw [ciSup_add (Set.finite_range _).bddAbove]
  exact iSup_congr fun i => h i i.2

/-- The time between the last event in `A` and the first in `B`, or zero. -/
private def distance (A B : Finset E) (t : E → ℝ) : ℝ := max 0 ((⨅ i : B, t i) - ⨆ i : A, t i)

private theorem continuous_distance (A B : Finset E) : Continuous (distance A B) :=
  continuous_const.max ((continuous_iInf B).sub (continuous_iSup A))

/-- The times are sums of distances. -/
private theorem sum_distance [DecidableEq E] {i : E} (hi : i ∈ C) (t : E → ℝ) :
    ∑ A ∈ C.powerset with i ∉ A ∧ A.Nonempty, distance A (C \ A) t = t i - ⨅ j : C, t j := by
  have h1 {A} (hA : A ∈ C.powerset.filter fun A => i ∉ A ∧ A.Nonempty) (s : ℝ) :
      s ∈ Set.Ico (⨆ j : A, t j) (⨅ j : ↥(C \ A), t j) ↔ A = {j ∈ C | t j ≤ s} := by
    simp only [mem_filter, mem_powerset] at hA
    have := hA.2.2.to_subtype
    have : Nonempty ↥(C \ A) := ⟨i, mem_sdiff.2 ⟨hi, hA.2.1⟩⟩
    constructor
    · intro h
      refine subset_antisymm (fun j hj => mem_filter.2 ⟨hA.1 hj, (apply_le_iSup hj t).trans h.1⟩)
        fun j hj => by_contra fun hjA => ?_
      obtain ⟨hj, hjs⟩ := mem_filter.1 hj
      exact (h.2.trans_le (iInf_le_apply (mem_sdiff.2 ⟨hj, hjA⟩) t)).not_ge hjs
    · intro h
      obtain ⟨⟨j, hj⟩, hj'⟩ := exists_eq_ciInf_of_finite (f := fun j : ↥(C \ A) => t j)
      obtain ⟨hjC, hjA⟩ := mem_sdiff.1 hj
      rw [h, mem_filter, not_and, not_le] at hjA
      exact ⟨ciSup_le fun k => (mem_filter.1 (h.subset k.2)).2, hj' ▸ hjA hjC⟩
  have h2 : Set.Ico (⨅ j : C, t j) (t i) = ⋃ A ∈ C.powerset.filter fun A => i ∉ A ∧ A.Nonempty,
      Set.Ico (⨆ j : A, t j) (⨅ j : ↥(C \ A), t j) := by
    have : Nonempty C := ⟨i, hi⟩
    ext s
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨⟨j, hj⟩, hj'⟩ := exists_eq_ciInf_of_finite (f := fun j : C => t j)
      have h2 : C.filter (t · ≤ s) ∈ C.powerset.filter fun A => i ∉ A ∧ A.Nonempty := by
        simp only [mem_filter, mem_powerset, filter_subset, true_and, not_and, not_le]
        exact ⟨fun _ => h.2, j, mem_filter.2 ⟨hj, hj'.trans_le h.1⟩⟩
      exact ⟨_, h2, (h1 h2 s).2 rfl⟩
    · rintro ⟨A, hA, hs⟩
      obtain ⟨hAC, hiA, j, hj⟩ := by simpa using hA
      exact ⟨(iInf_le_apply (hAC hj) t).trans ((apply_le_iSup hj t).trans hs.1),
        hs.2.trans_le (iInf_le_apply (mem_sdiff.2 ⟨hi, hiA⟩) t)⟩
  have h3 := congrArg volume.real h2
  rw [Real.volume_real_Ico_of_le (iInf_le_apply hi t), measureReal_biUnion_finset
    (fun A hA A' hA' h => Set.disjoint_left.2 fun s hs hs' =>
      h (((h1 hA s).1 hs).trans ((h1 hA' s).1 hs').symm))
    (fun _ _ => measurableSet_Ico) fun _ _ => measure_Ico_lt_top.ne] at h3
  rw [h3]
  exact sum_congr rfl fun A _ => by rw [Real.volume_real_Ico, max_comm, distance]

variable [Fintype E]

/-! ## Means -/

/-- The bump function of the means. -/
private def bump (E : Type) [Fintype E] : ContDiffBump (0 : E → ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The mean value of a function after small changes of all times. -/
private def smooth (f : (E → ℝ) → ℝ) (τ : E → ℝ) : ℝ := ∫ y, (bump E).normed volume y * f (τ - y)

section

variable {f g : (E → ℝ) → ℝ}

private theorem integrable (hf : Continuous f) (τ : E → ℝ) :
    Integrable fun y => (bump E).normed volume y * f (τ - y) :=
  ((bump E).continuous_normed.mul (hf.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport (bump E).hasCompactSupport_normed.mul_right

private theorem smooth_mono (hf : Continuous f) (hg : Continuous g) {τ' : E → ℝ}
    (h : ∀ y : E → ℝ, (∀ i, |y i| ≤ 1 / 2) → f (τ - y) ≤ g (τ' - y)) :
    smooth f τ ≤ smooth g τ' := by
  refine integral_mono (integrable hf τ) (integrable hg τ') fun y => ?_
  by_cases hy : (bump E).normed volume y = 0
  · simp only [hy, zero_mul, le_refl]
  · have h1 := (bump E).support_normed_eq (μ := volume) ▸ Function.mem_support.2 hy
    exact mul_le_mul_of_nonneg_left (h y fun i =>
      ((norm_le_pi_norm y i).trans (mem_ball_zero_iff.1 h1).le)) ((bump E).nonneg_normed y)

private theorem smooth_congr (hf : Continuous f) (hg : Continuous g) {τ' : E → ℝ}
    (h : ∀ y : E → ℝ, (∀ i, |y i| ≤ 1 / 2) → f (τ - y) = g (τ' - y)) :
    smooth f τ = smooth g τ' :=
  (smooth_mono hf hg fun y hy => (h y hy).le).antisymm
    (smooth_mono hg hf fun y hy => (h y hy).ge)

private theorem smooth_const (c : ℝ) (τ : E → ℝ) : smooth (fun _ => c) τ = c := by
  rw [smooth, integral_mul_const, (bump E).integral_normed, one_mul]

private theorem smooth_sub (hf : Continuous f) (hg : Continuous g) (τ : E → ℝ) :
    smooth (fun t => f t - g t) τ = smooth f τ - smooth g τ := by
  simp only [smooth, mul_sub]
  exact integral_sub (integrable hf τ) (integrable hg τ)

private theorem smooth_comp_neg (f : (E → ℝ) → ℝ) (τ : E → ℝ) :
    smooth (fun t => f (-t)) τ = smooth f (-τ) := by
  rw [smooth, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ContDiffBump.normed_neg]
  congr 2
  abel

private theorem smooth_apply (i : E) (τ : E → ℝ) : smooth (fun t => t i) τ = τ i := by
  have h1 := smooth_comp_neg (fun t => t i) (-τ)
  rw [neg_neg, smooth_congr (g := fun t => 2 * τ i - t i) (τ' := τ) (by fun_prop) (by fun_prop)
    fun y _ => by simp only [Pi.neg_apply, Pi.sub_apply]; ring,
    smooth_sub continuous_const (continuous_apply i), smooth_const] at h1
  linarith

end

/-! ## Lengths -/

/-- The smooth maximum is at least the maximum. -/
theorem le_softMax {i : E} (hi : i ∈ A) (τ : E → ℝ) : τ i ≤ softMax A τ :=
  (smooth_apply i τ).ge.trans
    (smooth_mono (continuous_apply i) (continuous_iSup A) fun y _ => apply_le_iSup hi (τ - y))

private theorem smooth_iInf (A : Finset E) (τ : E → ℝ) :
    smooth (fun t : E → ℝ => ⨅ i : A, t i) τ = -softMax A (-τ) := by
  simp only [iInf_eq A, smooth, mul_neg, integral_neg]
  exact congrArg Neg.neg (smooth_comp_neg (fun t : E → ℝ => ⨆ i : A, t i) τ)

/-- **The length of the cut** between the events in `A` and those in `B`: the mean value of the time
between the last of the former and the first of the latter, or zero, after small changes of all
times. -/
def cutLength (A B : Finset E) (τ : E → ℝ) : ℝ :=
  let φ : ContDiffBump (0 : E → ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  ∫ y, φ.normed volume y * max 0 ((⨅ i : B, (τ i - y i)) - ⨆ i : A, (τ i - y i))

private theorem cutLength_eq (A B : Finset E) : cutLength A B = smooth (distance A B) := rfl

/-- Lengths are smooth functions of the times. -/
theorem contDiff_cutLength (A B : Finset E) : ContDiff ℝ ∞ (cutLength A B) :=
  (bump E).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (bump E).contDiff_normed (continuous_distance A B).locallyIntegrable

/-- Lengths are not negative. -/
theorem cutLength_nonneg (A B : Finset E) (τ : E → ℝ) : 0 ≤ cutLength A B τ :=
  integral_nonneg fun y => mul_nonneg ((bump E).nonneg_normed y) (le_max_left _ _)

private theorem cutLength_le {i j : E} (hi : i ∈ A) (hj : j ∈ B) (τ : E → ℝ) :
    cutLength A B τ ≤ max 0 (τ j - τ i + 1) := by
  refine (smooth_mono (continuous_distance A B) continuous_const (τ' := τ) fun y hy =>
    max_le_max_left 0 ?_).trans_eq (smooth_const _ τ)
  have h1 := iInf_le_apply hj (τ - y)
  have h2 := apply_le_iSup hi (τ - y)
  simp only [Pi.sub_apply] at h1 h2 ⊢
  linarith [(abs_le.1 (hy i)).2, (abs_le.1 (hy j)).1]

/-- **Large lengths are gaps.** -/
theorem cutLength_eq_gap (hA : A.Nonempty) (hB : B.Nonempty)
    (h : 2 ≤ cutLength A B τ ∨ 2 ≤ gap A B τ) : cutLength A B τ = gap A B τ := by
  have h1 : ∀ i ∈ A, ∀ j ∈ B, τ i + 1 ≤ τ j := fun i hi j hj => by
    rcases h with h | h
    · by_contra! h1
      rcases le_max_iff.1 (h.trans (cutLength_le hi hj τ)) with h2 | h2 <;> linarith
    · exact add_one_le_of_le_gap h hi hj
  have := hA.to_subtype
  have := hB.to_subtype
  rw [gap, ← smooth_iInf]
  refine (smooth_congr (continuous_distance A B) ((continuous_iInf B).sub (continuous_iSup A))
    fun y hy => max_eq_right (sub_nonneg.2 (ciSup_le fun i => le_ciInf fun j => ?_))).trans
    (smooth_sub (continuous_iInf B) (continuous_iSup A) τ)
  simp only [Pi.sub_apply]
  linarith [h1 i i.2 j j.2, (abs_le.1 (hy i)).1, (abs_le.1 (hy j)).2]

/-- Lengths do not change if all times change by the same amount. -/
theorem cutLength_congr {τ' : E → ℝ} {c : ℝ} (h : ∀ i ∈ A, τ i = τ' i + c)
    (h' : ∀ i ∈ B, τ i = τ' i + c) (hA : A.Nonempty) (hB : B.Nonempty) :
    cutLength A B τ = cutLength A B τ' := by
  refine smooth_congr (continuous_distance A B) (continuous_distance A B) fun y _ => ?_
  have h1 : ∀ i ∈ A, (τ - y) i = (τ' - y) i + c := fun i hi => by
    simp only [Pi.sub_apply, h i hi]
    ring
  have h2 : ∀ i ∈ B, (-(τ - y)) i = (-(τ' - y)) i + -c := fun i hi => by
    simp only [Pi.neg_apply, Pi.sub_apply, h' i hi]
    ring
  rw [distance, distance, iInf_eq, iInf_eq, iSup_eq_add hA h1, iSup_eq_add hB h2]
  ring_nf

/-- If not all events in `A` are earlier than those in `B`, the length is zero. -/
theorem cutLength_eq_zero {i j : E} (hi : i ∈ A) (hj : j ∈ B) (h : τ j + 1 ≤ τ i) :
    cutLength A B τ = 0 :=
  ((cutLength_le hi hj τ).trans_eq (max_eq_left (by linarith))).antisymm (cutLength_nonneg A B τ)

variable [DecidableEq E]

/-- Events much later than both parts do not count. -/
theorem cutLength_union_right (hB : B.Nonempty) (h : 2 ≤ gap (A ∪ B) D τ) :
    cutLength A (B ∪ D) τ = cutLength A B τ := by
  refine smooth_congr (continuous_distance _ _) (continuous_distance _ _) fun y hy => ?_
  obtain ⟨j, hj⟩ := hB
  rw [distance, distance, iInf_eq, iInf_eq B,
    iSup_union (t := -(τ - y)) ⟨j, hj⟩ fun i hi => ⟨j, hj, neg_le_neg ?_⟩]
  simp only [Pi.sub_apply]
  linarith [add_one_le_of_le_gap h (mem_union_right A hj) hi, (abs_le.1 (hy i)).2,
    (abs_le.1 (hy j)).1]

/-- Events much earlier than both parts do not count. -/
theorem cutLength_union_left (hB : B.Nonempty) (h : 2 ≤ gap A (B ∪ D) τ) :
    cutLength (A ∪ B) D τ = cutLength B D τ := by
  refine smooth_congr (continuous_distance _ _) (continuous_distance _ _) fun y hy => ?_
  obtain ⟨j, hj⟩ := hB
  rw [distance, distance, union_comm, iSup_union ⟨j, hj⟩ fun i hi => ⟨j, hj, ?_⟩]
  simp only [Pi.sub_apply]
  linarith [add_one_le_of_le_gap h hi (mem_union_left D hj), (abs_le.1 (hy i)).1,
    (abs_le.1 (hy j)).2]

/-- **The times are sums of lengths** of cuts, up to the smooth minimum. -/
theorem sum_cutLength {i : E} (hi : i ∈ C) (τ : E → ℝ) :
    ∑ A ∈ C.powerset with i ∉ A ∧ A.Nonempty, cutLength A (C \ A) τ = τ i + softMax C (-τ) := by
  have h1 : ∑ A ∈ C.powerset with i ∉ A ∧ A.Nonempty, cutLength A (C \ A) τ =
      smooth (fun t => t i - ⨅ j : C, t j) τ := by
    simp only [smooth, ← sum_distance hi, mul_sum]
    exact (integral_finsetSum _ fun A _ => integrable (continuous_distance _ _) τ).symm
  rw [h1, smooth_sub (continuous_apply i) (continuous_iInf C), smooth_apply, smooth_iInf,
    sub_neg_eq_add]

end FurtherProofs.SingularCube
