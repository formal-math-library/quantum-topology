/-
Where the necks in a cube meet the graphs of the links and each other.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Complex
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InCube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.WithSteps

/-!
# The levels of the necks in a cube

A neck round two changes in a ball of a cube crosses the graphs of the links, and the other necks,
only in the middle of the shell of its ball.  Links which come before both changes lie before the
neck, and those which come after both changes lie after it.

## Main definition

* `FurtherProofs.SingularCube.IsNarrow N m α`: near their ends, the steps of a cube change the
  graphs by little.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsNeck.mem_Icc_of_graph`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.IsNeck.mem_Icc_of_ne`
* `FurtherProofs.SingularCube.SaddleCube.Realization.graph_add_one_le`,
  `FurtherProofs.SingularCube.SaddleCube.Realization.add_one_le_graph`
-/

open Filter Manifold Metric Set
open scoped ContDiff Quaternion Topology

namespace FurtherProofs.SingularCube

open Orbifold

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ}

/-- Near the beginning and the end of a step of a cube, where it is less than `2 * α` or more than
`1 - 2 * α`, the graphs change by at most `1 / 4`. -/
structure IsNarrow (N m : ℕ) (α : ℝ) : Prop where
  pos : 0 < α
  mul_abs_level_le (v : Fin N → Fin (m + 1)) (k : Fin N) :
    2 * α * |innerLevel v k - outerLevel v| ≤ 1 / 4
  mul_abs_time_le (k : Fin N) (i j : Fin m) : 2 * α * |eventTime k i - eventTime k j| ≤ 1 / 4

theorem exists_isNarrow (N m : ℕ) : ∃ α, IsNarrow N m α := by
  have h (c : ℝ) : ∀ᶠ α in 𝓝[>] (0 : ℝ), 2 * α * c ≤ 1 / 4 :=
    (((by fun_prop : Continuous fun α : ℝ => 2 * α * c).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_le_const (by norm_num)
  obtain ⟨α, h0, h1, h2⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_all.2 fun v => eventually_all.2 fun k => h |innerLevel v k - outerLevel v|).and
      (eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
        h |eventTime k i - eventTime k j|))).exists
  exact ⟨α, h0, h1, h2⟩

variable {X : SaddleCube N} {R : X.Realization (m + 1)} {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯}
  (hs : X.AreSteps s) {α δ : ℝ} (hα : IsNarrow N (m + 1) α) (hδ : δ ≤ 1 / 4) {k : Fin N} {j : Fin m}
  {P : Set S3} (hP : ∀ l ≠ k, Disjoint P (X.ball l '' closedBall 0 (3 / 2))) {D : SliceDatum (𝓡 3)}
  {c : OpenPartialHomeomorph (ℝ × D.Slice)
    (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))}
  {n : ℝ × D.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × S3 → ℝ}
  (h : R.IsNeck k j.succ j.castSucc P (s k) δ D c n f) {p : ℝ × S3}

/-- In a ball a link does not lie near the beginning of a change. -/
private theorem innerLevel_add_nine_le_or (v : Fin N → Fin (m + 1)) (i : Fin N) (j : Fin m) :
    innerLevel v i + 9 ≤ eventTime i j ∨ eventTime i j + 10 ≤ innerLevel v i :=
  (le_or_gt j.succ (v i)).imp innerLevel_add_nine_le fun h =>
    eventTime_add_ten_le (Fin.le_castSucc_iff.2 h)

/-- Changes which begin at nearby times are equal. -/
private theorem eq_of_abs_sub_lt {i i' : Fin N} {j j' : Fin m}
    (h : |eventTime i j - eventTime i' j'| < 10) : i = i' ∧ j = j' :=
  Prod.mk.inj (by_contra fun hi => h.not_ge (ten_le_abs_eventTime_sub hi))

/-- Near the end of a step a function is near its value there. -/
private theorem abs_sub_le {t x y : ℝ} (ht : t ≤ 1) (ht' : 1 - 2 * α < t)
    (h : 2 * α * |y - x| ≤ 1 / 4) : |x + t * (y - x) - y| ≤ 1 / 4 := by
  rw [show x + t * (y - x) - y = -((1 - t) * (y - x)) by ring, abs_neg, abs_mul,
    abs_of_nonneg (sub_nonneg.2 ht)]
  exact (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans h

namespace SaddleCube.Realization.IsNeck

include hs hα h

/-- Where the step has hardly begun a neck lies near the change which comes first. -/
private theorem mem_Ioo_of_lt (hp : f p < δ) (h1 : s k p.2 < 2 * α) :
    p.1 ∈ Ioo (eventTime k j.succ - 4) (eventTime k j.succ + 21 / 4) := by
  have h2 : s k p.2 * (eventTime k j.castSucc - eventTime k j.succ) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (hs.mem_Icc k _).1).trans
      ((mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)).trans (hα.mul_abs_time_le k _ _))
  exact ⟨(h.mem_Ioo hp).1, (h.mem_Ioo hp).2.trans_le (by linarith)⟩

include hδ

/-- Where the step is nearly over a neck lies near one of two times. -/
private theorem abs_sub_le_or (hp : |f p| < δ) (h1 : 2 * α ≤ s k p.2) (h2 : 1 - 2 * α < s k p.2) :
    |p.1 - (eventTime k j.succ - 3)| ≤ 1 / 2 ∨
      |p.1 - (eventTime k j.castSucc + 9 / 2)| ≤ 1 / 2 := by
  have h3 := h.mem_target hp
  have h4 := h.source_eq ▸ c.map_target h3
  have h5 : c ((c.symm p).1, (c.symm p).2) = p := c.right_inv h3
  have h6 := abs_le.1 (abs_sub_le (hs.mem_Icc k p.2).2 h2
    (hα.mul_abs_time_le k j.castSucc j.succ))
  obtain ⟨y, hy⟩ := h.exists_eq_or h4.1 (u := (c.symm p).2) <| by
    rw [h5]
    exact ((mul_pos two_pos hα.pos).trans_le h1).ne'
  rw [abs_le, abs_le]
  refine hy.imp (fun hy => ?_) fun hy => ?_
  · have h7 := congrArg Prod.fst (h5.symm.trans (hy _ h4.1))
    dsimp only at h7
    constructor <;> linarith [h4.1.1, h4.1.2]
  · obtain rfl : p.2 = y := congrArg Prod.snd (h5.symm.trans (hy _ h4.1))
    have h7 := congrArg Prod.fst (h5.symm.trans (hy _ h4.1))
    dsimp only at h7
    constructor <;> linarith [h4.1.1, h4.1.2, h6.1, h6.2]

include hP

omit hα hδ in
/-- The graphs near a neck. -/
private theorem graph_eq (hp : f p < δ) (v : Fin N → Fin (m + 2)) : (R.withSteps hs).graph v p.2 =
    outerLevel v + s k p.2 * (innerLevel v k - outerLevel v) :=
  R.withSteps_graph_eq hs v fun l hl hy =>
    disjoint_left.1 (hP l hl) (h.mem hp) (image_mono ball_subset_closedBall hy)

/-- **A neck crosses the graphs** only in the middle of the shell of its ball. -/
theorem mem_Icc_of_graph (hp : |f p| < δ) {v : Fin N → Fin (m + 2)}
    (hv : |p.1 - (R.withSteps hs).graph v p.2| ≤ 1) : s k p.2 ∈ Icc (2 * α) (1 - 2 * α) := by
  rw [h.graph_eq hs hP (lt_of_abs_lt hp), abs_le] at hv
  have h1 : 2 * α ≤ s k p.2 := by
    by_contra! h1
    have h2 := h.mem_Ioo_of_lt hs hα (lt_of_abs_lt hp) h1
    have h3 : |s k p.2 * (innerLevel v k - outerLevel v)| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (hs.mem_Icc k p.2).1]
      exact (mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)).trans (hα.mul_abs_level_le v k)
    rw [abs_le] at h3
    rcases outerLevel_add_nine_le_or v k j.succ with h4 | h4 <;> linarith [h2.1, h2.2]
  refine ⟨h1, not_lt.1 fun h2 => ?_⟩
  have h3 := abs_le.1 (abs_sub_le (hs.mem_Icc k p.2).2 h2 (hα.mul_abs_level_le v k))
  rcases h.abs_sub_le_or hs hα hδ hp h1 h2 with h4 | h4 <;> rw [abs_le] at h4
  · rcases innerLevel_add_nine_le_or v k j.succ with h5 | h5 <;> linarith
  · rcases innerLevel_add_nine_le_or v k j.castSucc with h5 | h5 <;> linarith

/-- **A neck crosses other necks** only in the middle of the shell of its ball. -/
theorem mem_Icc_of_ne {k' : Fin N} {j' : Fin m} (hkj : (k, j) ≠ (k', j')) {P' : Set S3}
    (hP' : ∀ l ≠ k', Disjoint P' (X.ball l '' closedBall 0 (3 / 2))) {D' : SliceDatum (𝓡 3)}
    {c' : OpenPartialHomeomorph (ℝ × D'.Slice)
      (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))}
    {n' : ℝ × D'.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f' : ℝ × S3 → ℝ}
    (h' : R.IsNeck k' j'.succ j'.castSucc P' (s k') δ D' c' n' f') (hp : |f p| < δ)
    (hp' : |f' p| < δ) : s k p.2 ∈ Icc (2 * α) (1 - 2 * α) := by
  have h0 := lt_of_abs_lt hp
  have h0' := lt_of_abs_lt hp'
  obtain rfl | hk := eq_or_ne k k'
  · have hj : j ≠ j' := fun hj => hkj (congrArg _ hj)
    have h1 : 2 * α ≤ s k p.2 := by
      by_contra! h1
      have h2 := h.mem_Ioo_of_lt hs hα h0 h1
      have h3 := h'.mem_Ioo_of_lt hs hα h0' h1
      exact hj (Fin.succ_injective _ (eq_of_abs_sub_lt (abs_lt.2
        ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩)).2)
    refine ⟨h1, not_lt.1 fun h2 => ?_⟩
    rcases h.abs_sub_le_or hs hα hδ hp h1 h2 with h3 | h3 <;>
      rcases h'.abs_sub_le_or hs hα hδ hp' h1 h2 with h4 | h4 <;> rw [abs_le] at h3 h4
    · exact hj (Fin.succ_injective _ (eq_of_abs_sub_lt (abs_lt.2
        ⟨by linarith, by linarith⟩)).2)
    · have h5 := (eq_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩ :
        |eventTime k j.succ - eventTime k j'.castSucc| < 10)).2
      rw [h5] at h3
      linarith
    · have h5 := (eq_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩ :
        |eventTime k j.castSucc - eventTime k j'.succ| < 10)).2
      rw [h5] at h3
      linarith
    · exact hj (Fin.castSucc_injective _ (eq_of_abs_sub_lt (abs_lt.2
        ⟨by linarith, by linarith⟩)).2)
  · have h1 := h.mem_Ioo h0
    have h2 := h'.mem_Ioo h0'
    rw [(hs.eventually_eq_zero k).self_of_nhdsSet _ fun hy => disjoint_left.1 (hP' k hk)
      (h'.mem h0') (image_mono ball_subset_closedBall hy), zero_mul] at h1
    rw [(hs.eventually_eq_zero k').self_of_nhdsSet _ fun hy => disjoint_left.1 (hP k' hk.symm)
      (h.mem h0) (image_mono ball_subset_closedBall hy), zero_mul] at h2
    exact (hk (eq_of_abs_sub_lt (abs_lt.2
      ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩)).1).elim

end SaddleCube.Realization.IsNeck

variable (R)

/-- **Links before both changes** lie before a neck round them. -/
theorem SaddleCube.Realization.graph_add_one_le (hp : eventTime k j.succ - 4 < p.1)
    (hy : ∀ l ≠ k, p.2 ∉ X.ball l '' Metric.ball 0 (3 / 2)) {v : Fin N → Fin (m + 2)}
    (hv : (j : ℕ) + 2 ≤ v k) : (R.withSteps hs).graph v p.2 + 1 ≤ p.1 := by
  have h1 := hs.mem_Icc k p.2
  have h2 : j.succ.succ ≤ v k := Fin.le_def.2 hv
  rw [R.withSteps_graph_eq hs v hy]
  linarith [mul_nonneg h1.1 (sub_nonneg.2 (innerLevel_add_nine_le h2)),
    mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 (outerLevel_add_nine_le (by simp) h2))]

/-- **Links of the tower after both changes** lie after a neck round them. -/
theorem SaddleCube.Realization.add_one_le_graph (hp : p.1 < eventTime k j.castSucc + 5)
    (hy : ∀ l ≠ k, p.2 ∉ X.ball l '' Metric.ball 0 (3 / 2)) {v : Fin N → Fin (m + 2)}
    (hv : v ∈ tower (m + 1) k) (hv' : (v k : ℕ) ≤ j) : p.1 + 1 ≤ (R.withSteps hs).graph v p.2 := by
  have h1 := hs.mem_Icc k p.2
  have h2 : v k ≤ j.castSucc.castSucc := Fin.le_def.2 hv'
  obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hv).2
  rw [R.withSteps_graph_eq hs v hy]
  linarith [mul_nonneg h1.1 (sub_nonneg.2 (eventTime_add_ten_le h2)), mul_nonneg
    (sub_nonneg.2 h1.2) (sub_nonneg.2 (eventTime_add_le h3 (fun i hi => (h4 i hi).le) h2))]

end FurtherProofs.SingularCube
