/-
Sums over the points of a string link at a level, and the sum of the integrals of an exact form
along the pairs of points of a string at equal heights.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPictureEdges
import Canon.Lemmas.Kontsevich.PushOff.Clamp
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Sums over the points at a level

Let the string picture `M` present a string link. The signed sum of a function of the points over
the points at a level is the signed sum over all edges, where an edge below or above the level
contributes its end point nearest to the level: at every critical point the contributions of its two
edges cancel. So the signed sum of a function of two points of a string over the pairs of points at
equal heights is a continuous function of the height.

## Main results

* `Kontsevich.PushOff.sum_dir_edgeClamp`: the sum over the points at a level as a sum over all
  edges.
* `Kontsevich.PushOff.sum_integral_eq_sub`: the signed sum of the integrals of an exact form along
  the pairs of points of a string at equal heights.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ} {h : ℝ}
  {p : Fin m → ℂ}

open Classical in
/-- The signed sum over all edges is the signed sum over the points at the level, up to the end
points of the strings. -/
theorem sum_dir_edgeClamp (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p) (X : Fin m → ℝ → ℂ)
    (t : ℝ) : ∑ e, M.dir e * X (M.strand e) (edgeClamp M T a b e t) =
      ∑ e, (if M.Alive e t then M.dir e * X (M.strand e) (edgeClamp M T a b e t) else 0) +
        ∑ i, (if h ≤ t then -X i 0 else 0) + ∑ i, (if t ≤ 0 then -X i 1 else 0) := by
  set R : Fin M.c → ℂ := fun e => if M.up e then if M.hi e ≤ t then X (M.strand e) (b e) else 0
    else if t ≤ M.lo e then -X (M.strand e) (b e) else 0 with hR
  set L : Fin M.c → ℂ := fun e => if M.up e then if t ≤ M.lo e then X (M.strand e) (a e) else 0
    else if M.hi e ≤ t then -X (M.strand e) (a e) else 0 with hL
  have h1 : ∀ e, M.dir e * X (M.strand e) (edgeClamp M T a b e t) =
      (if M.Alive e t then M.dir e * X (M.strand e) (edgeClamp M T a b e t) else 0) + L e + R e :=
    fun e => by
      have hlt := hM.lo_lt_hi e
      simp only [hL, hR]
      rcases le_or_gt t (M.lo e) with h1 | h1
      · have h2 : ¬ M.Alive e t := fun h => h.1.not_ge h1
        have h3 : ¬ M.hi e ≤ t := fun h => (hlt.trans_le h).not_ge h1
        rw [edgeClamp_of_le_lo h1, StringPicture.dir]
        cases M.up e <;> simp [h1, h2, h3]
      · rcases le_or_gt (M.hi e) t with h2 | h2
        · have h3 : ¬ M.Alive e t := fun h => h.2.not_ge h2
          rw [edgeClamp_of_hi_le hP h2, StringPicture.dir]
          cases M.up e <;> simp [h1.not_ge, h2, h3]
        · have h3 : M.Alive e t := ⟨h1, h2⟩
          cases M.up e <;> simp [h1.not_ge, h2.not_ge, h3]
  have h2 : ∑ e, L e + ∑ e, R e = ∑ e, (if M.IsFirst e then L e else 0) +
      ∑ e, (if M.IsTip e then 0 else R e) := by
    have h3 := sum_ite_isFirst M L
    have h4 : ∀ e, (if M.IsTip e then L (M.next e) else 0) = -(if M.IsTip e then R e else 0) :=
      fun e => by
        by_cases he : M.IsTip e
        · rw [if_pos he, if_pos he]
          simp only [hL, hR, hM.up_next e he, he.strand_next, (hP.tip e he).1]
          cases hu : M.up e
          · by_cases ht : t ≤ M.lo e <;> simp [hM.lo_next e he hu, ht]
          · by_cases ht : M.hi e ≤ t <;> simp [hM.hi_next e he hu, ht]
        · rw [if_neg he, if_neg he, neg_zero]
    rw [Finset.sum_congr rfl fun e _ => h4 e, Finset.sum_neg_distrib] at h3
    have h5 : ∑ e, L e = ∑ e, (if M.IsFirst e then L e else 0) +
        ∑ e, (if M.IsFirst e then 0 else L e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    have h6 : ∑ e, R e = ∑ e, (if M.IsTip e then R e else 0) +
        ∑ e, (if M.IsTip e then 0 else R e) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h5, h6, h3]
    ring
  have h3 : ∑ e, (if M.IsFirst e then L e else 0) = ∑ i, (if h ≤ t then -X i 0 else 0) := by
    rw [← hM.sum_isFirst]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : M.IsFirst e
    · rw [if_pos he, if_pos he]
      simp only [hL, (hM.first e he).1, (hM.first e he).2, hP.first e he]
      simp
    · rw [if_neg he, if_neg he]
  have h4 : ∑ e, (if M.IsTip e then 0 else R e) = ∑ i, (if t ≤ 0 then -X i 1 else 0) := by
    rw [← hM.sum_not_isTip]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : M.IsTip e
    · rw [if_pos he, if_pos he]
    · rw [if_neg he, if_neg he]
      simp only [hR, (hM.last e he).1, (hM.last e he).2, hP.last e he]
      simp
  rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_add_distrib, Finset.sum_add_distrib,
    add_assoc, h2, h3, h4, add_assoc]

/-- No edge has heights below the bottom of the box. -/
theorem lo_nonneg (hM : M.IsMorseLike h p) (e : Fin M.c) : 0 ≤ M.lo e := by
  by_cases he : M.IsTip e
  · exact (hM.lo_pos_of_isTip he).le
  · exact (hM.last e he).2.ge

/-- No edge has heights above the top of the box. -/
theorem hi_le (hM : M.IsMorseLike h p) (e : Fin M.c) : M.hi e ≤ h := by
  by_cases he : M.IsFirst e
  · exact (hM.first e he).2.le
  · exact (hM.hi_lt_of_not_isFirst he).le

open Classical in
theorem sum_dir_edgeClamp_of_mem (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p)
    (X : Fin m → ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo 0 h) :
    ∑ e, M.dir e * X (M.strand e) (edgeClamp M T a b e t) =
      ∑ e, if M.Alive e t then M.dir e * X (M.strand e) (edgeClamp M T a b e t) else 0 := by
  rw [sum_dir_edgeClamp hP hM]
  simp [ht.1.not_ge, ht.2.not_ge]

theorem sum_dir_edgeClamp_zero (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p) (hh : 0 < h)
    (X : Fin m → ℝ → ℂ) :
    ∑ e, M.dir e * X (M.strand e) (edgeClamp M T a b e 0) = -∑ i, X i 1 := by
  have h1 : ∀ e, ¬ M.Alive e 0 := fun e he => he.1.not_ge (lo_nonneg hM e)
  rw [sum_dir_edgeClamp hP hM]
  simp [h1, hh.not_ge]

theorem sum_dir_edgeClamp_top (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p) (hh : 0 < h)
    (X : Fin m → ℝ → ℂ) :
    ∑ e, M.dir e * X (M.strand e) (edgeClamp M T a b e h) = -∑ i, X i 0 := by
  have h1 : ∀ e, ¬ M.Alive e h := fun e he => he.2.not_ge (hi_le hM e)
  rw [sum_dir_edgeClamp hP hM]
  simp [h1, hh.not_ge]

/-- **The sum of the integrals of an exact form along the pairs of points of a string at equal
heights.** It is the difference of the values of the function at the two ends of the string. -/
theorem sum_integral_eq_sub (hP : M.PresentsBy T a b) (hM : M.IsMorseLike h p) (hh : 0 < h)
    (i : Fin m) {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2) (Icc 0 1 ×ˢ Icc 0 1))
    {φ : Fin M.c × Fin M.c → ℝ → ℂ}
    (hφ : ∀ q, M.strand q.1 = i → M.strand q.2 = i → MeasureTheory.Integrable (φ q))
    (hdead : ∀ q t, ¬ (M.Alive q.1 t ∧ M.Alive q.2 t) → φ q t = 0)
    (hd : ∀ q t, M.strand q.1 = i → M.strand q.2 = i → M.Alive q.1 t → M.Alive q.2 t →
      HasDerivAt (fun t => M.dir q.1 * M.dir q.2 *
        G (edgeParam M T a b q.1 t) (edgeParam M T a b q.2 t)) (φ q t) t) :
    ∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, φ q t = G 0 0 - G 1 1 := by
  classical
  set σ := edgeClamp M T a b with hσ
  set Y : Fin m → ℝ → Fin m → ℝ → ℂ := fun j s k t => if j = i ∧ k = i then G s t else 0 with hY
  set Φ : ℝ → ℂ := fun t =>
    ∑ e, M.dir e * ∑ f, M.dir f * Y (M.strand e) (σ e t) (M.strand f) (σ f t) with hΦ
  have h0 : Φ 0 = G 1 1 := by
    refine (sum_dir_edgeClamp_zero hP hM hh fun j s =>
      ∑ f, M.dir f * Y j s (M.strand f) (σ f 0)).trans ?_
    rw [Finset.sum_congr rfl fun j _ => sum_dir_edgeClamp_zero hP hM hh (Y j 1)]
    simp [hY, ite_and]
  have h1 : Φ h = G 0 0 := by
    refine (sum_dir_edgeClamp_top hP hM hh fun j s =>
      ∑ f, M.dir f * Y j s (M.strand f) (σ f h)).trans ?_
    rw [Finset.sum_congr rfl fun j _ => sum_dir_edgeClamp_top hP hM hh (Y j 0)]
    simp [hY, ite_and]
  have hc : Continuous Φ := by
    refine continuous_finsetSum _ fun e _ => continuous_const.mul
      (continuous_finsetSum _ fun f _ => continuous_const.mul ?_)
    simp only [hY]
    split_ifs
    · exact hG.comp_continuous ((continuous_edgeClamp hP e).prodMk (continuous_edgeClamp hP f))
        fun t => ⟨edgeClamp_mem hP e t, edgeClamp_mem hP f t⟩
    · exact continuous_const
  set E : Finset (Fin M.c × Fin M.c) :=
    Finset.univ.filter fun q => M.strand q.1 = i ∧ M.strand q.2 = i with hE
  have hφ' : ∀ q ∈ E, MeasureTheory.Integrable (φ q) := fun q hq =>
    hφ q (Finset.mem_filter.1 hq).2.1 (Finset.mem_filter.1 hq).2.2
  have hsum : ∀ t ∈ Ioo 0 h, Φ t = ∑ q ∈ E, if M.Alive q.1 t ∧ M.Alive q.2 t then
      M.dir q.1 * M.dir q.2 * G (σ q.1 t) (σ q.2 t) else 0 := fun t ht => by
    have h3 : ∀ j s, ∑ f, M.dir f * Y j s (M.strand f) (σ f t) =
        ∑ f, if M.Alive f t then M.dir f * Y j s (M.strand f) (σ f t) else 0 := fun j s =>
      sum_dir_edgeClamp_of_mem hP hM (Y j s) ht
    refine (sum_dir_edgeClamp_of_mem hP hM (fun j s =>
      ∑ f, M.dir f * Y j s (M.strand f) (σ f t)) ht).trans ?_
    simp only [h3]
    rw [hE, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : M.Alive e t
    · rw [if_pos he, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : M.Alive f t
      · simp only [hY, mul_ite, mul_zero, he, hf, and_self, if_true, mul_assoc]
        rfl
      · simp [hf]
    · simp [he]
  have hd' : ∀ t ∈ Ioo 0 h \ (range M.lo ∪ range M.hi), HasDerivAt Φ (∑ q ∈ E, φ q t) t := by
    rintro t ⟨ht, hreg⟩
    have h3 : ∀ e, ∀ᶠ x in 𝓝 t, M.Alive e x ↔ M.Alive e t := fun e => by
      have h4 : M.lo e ≠ t := fun h => hreg (Or.inl ⟨e, h⟩)
      have h5 : M.hi e ≠ t := fun h => hreg (Or.inr ⟨e, h⟩)
      have h6 : ∀ᶠ x in 𝓝 t, M.lo e < x ↔ M.lo e < t := by
        rcases lt_or_gt_of_ne h4 with h | h
        · filter_upwards [lt_mem_nhds h] with x hx using iff_of_true hx h
        · filter_upwards [gt_mem_nhds h] with x hx using iff_of_false hx.not_gt h.not_gt
      have h7 : ∀ᶠ x in 𝓝 t, x < M.hi e ↔ t < M.hi e := by
        rcases lt_or_gt_of_ne h5 with h | h
        · filter_upwards [lt_mem_nhds h] with x hx using iff_of_false hx.not_gt h.not_gt
        · filter_upwards [gt_mem_nhds h] with x hx using iff_of_true hx h
      filter_upwards [h6, h7] with x h8 h9 using and_congr h8 h9
    have h4 : Φ =ᶠ[𝓝 t] fun x => ∑ q ∈ E, if M.Alive q.1 t ∧ M.Alive q.2 t then
        M.dir q.1 * M.dir q.2 * G (edgeParam M T a b q.1 x) (edgeParam M T a b q.2 x) else 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2, eventually_all.2 h3] with x hx h5
      rw [hsum x hx]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h6 : M.Alive q.1 t ∧ M.Alive q.2 t
      · have h7 := (h5 q.1).2 h6.1
        have h8 := (h5 q.2).2 h6.2
        rw [if_pos h6, if_pos ⟨h7, h8⟩, hσ, edgeClamp_of_alive h7, edgeClamp_of_alive h8]
      · rw [if_neg h6, if_neg fun h7 => h6 ⟨(h5 q.1).1 h7.1, (h5 q.2).1 h7.2⟩]
    refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.fun_sum fun q hq => ?_) h4
    by_cases h6 : M.Alive q.1 t ∧ M.Alive q.2 t
    · simp only [h6, and_self, if_true]
      obtain ⟨-, h7, h8⟩ := Finset.mem_filter.1 hq
      exact hd q t h7 h8 h6.1 h6.2
    · simp only [if_neg h6, hdead q t h6]
      exact hasDerivAt_const t 0
  have h2 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le Φ
    (fun t => ∑ q ∈ E, φ q t) hh.le ((finite_range M.lo).union (finite_range M.hi)).countable
    hc.continuousOn hd' (MeasureTheory.integrable_finsetSum E hφ').intervalIntegrable
  rw [← h0, ← h1, ← h2,
    intervalIntegral.integral_finsetSum fun q hq => (hφ' q hq).intervalIntegrable]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [intervalIntegral.integral_of_le hh.le]
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    hdead q t fun h3 => ht ?_).symm
  exact ⟨(lo_nonneg hM q.1).trans_lt h3.1.1, (h3.1.2.trans_le (hi_le hM q.1)).le⟩

end Kontsevich.PushOff

end
