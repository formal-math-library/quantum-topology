/-
Two curves that cross once, near the crossing.
-/
import Canon.Lemmas.Surface.Curve
import Canon.Surface.CrossOnce
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# The two sides of a crossing

A curve that crosses the middle circle of an open annulus once passes there from one side of the
annulus to the other.

## Main results

* `FurtherNotions.CutComplex.exists_heights`: the curve read in the annulus, near the crossing.
-/

open Set Topology Surface

namespace FurtherNotions.CutComplex

variable {S : Type*} [TopologicalSpace S]

/-- A continuous function without zeros on a preconnected set has one sign there. -/
theorem mul_pos_of_isPreconnected {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {f : α → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : 0 < f x * f y := by
  by_contra h
  have h1 : (0 : ℝ) ∈ f '' s := by
    rcases lt_or_gt_of_ne (h0 x hx) with hx0 | hx0 <;>
      rcases lt_or_gt_of_ne (h0 y hy) with hy0 | hy0
    · exact (h (mul_pos_of_neg_of_neg hx0 hy0)).elim
    · exact hs.intermediate_value hx hy hf ⟨hx0.le, hy0.le⟩
    · exact hs.intermediate_value hy hx hf ⟨hy0.le, hx0.le⟩
    · exact (h (mul_pos hx0 hy0)).elim
  obtain ⟨z, hz, hz0⟩ := h1
  exact h0 z hz hz0

/-- An injective continuous function that vanishes at zero changes its sign there. -/
theorem mul_neg_of_injOn {ε : ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (Ioo (-ε) ε))
    (hi : InjOn v (Ioo (-ε) ε)) (h0 : v 0 = 0) {t : ℝ} (ht : t ∈ Ioo 0 ε) : v t * v (-t) < 0 := by
  have hsub : Icc (-t) t ⊆ Ioo (-ε) ε := fun s hs => ⟨by linarith [hs.1, ht.2], hs.2.trans_lt ht.2⟩
  have h1 : -t ∈ Icc (-t) t := ⟨le_rfl, by linarith [ht.1]⟩
  have h2 : t ∈ Icc (-t) t := ⟨by linarith [ht.1], le_rfl⟩
  have h3 : (0 : ℝ) ∈ Icc (-t) t := ⟨by linarith [ht.1], ht.1.le⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by linarith [ht.1]) (hv.mono hsub)
    (hi.mono hsub) with h | h
  · have a := h h1 h3 (by linarith [ht.1])
    have b := h h3 h2 ht.1
    rw [h0] at a b
    exact mul_neg_of_pos_of_neg b a
  · have a := h h1 h3 (by linarith [ht.1])
    have b := h h3 h2 ht.1
    rw [h0] at a b
    exact mul_neg_of_neg_of_pos b a

/-- Numbers on the side of zero opposite to a third one are on one side. -/
theorem mul_pos_of_mul_neg {x y z : ℝ} (h : x * y < 0) (h' : y * z < 0) : 0 < x * z := by
  have h1 := mul_pos_of_neg_of_neg h h'
  rw [show x * y * (y * z) = x * z * (y * y) by ring] at h1
  exact (pos_iff_pos_of_mul_pos h1).2 (mul_self_pos.2 (right_ne_zero_of_mul h.ne))

/-- **The sides of a crossing.** Let the closed curve `γ` cross the middle circle of the annulus `A`
once, at the parameter `1`.  Near the crossing it is read in the annulus as a path `u`, whose height
has different signs before and after it. -/
theorem exists_heights {A : Circle × ℝ → S} (hA : IsOpenEmbedding A) {γ : Circle → S}
    (hγ : IsEmbedding γ) (h : CrossOnce (A '' (univ ×ˢ {0})) (range γ))
    (h1 : γ 1 ∈ A '' (univ ×ˢ {0})) :
    ∃ (ε : ℝ) (u : ℝ → Circle × ℝ), 0 < ε ∧ ContinuousOn u (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε, A (u t) = γ (Circle.exp t)) ∧ (u 0).2 = 0 ∧
        ((∀ t ∈ Ioo 0 ε, 0 < (u t).2 ∧ (u (-t)).2 < 0) ∨
          ∀ t ∈ Ioo 0 ε, (u t).2 < 0 ∧ 0 < (u (-t)).2) := by
  obtain ⟨φ, hφ, hx, hφe, hφc⟩ := h
  have hcore : ∀ q, A q ∈ A '' (univ ×ˢ {0}) ↔ q.2 = 0 := fun q =>
    (hA.injective.mem_set_image).trans (by simp)
  have hγ1 : γ 1 = φ (0, 0) := hx.le ⟨h1, mem_range_self 1⟩
  set P := hA.toOpenPartialHomeomorph A with hP
  set Q := hφ.toOpenPartialHomeomorph φ with hQ
  have hPA : ∀ y ∈ range A, A (P.symm y) = y := fun y hy => P.right_inv (by simpa [P] using hy)
  have hPs : ∀ q, P.symm (A q) = q := fun q => P.left_inv (by simp [P])
  have hQφ : ∀ y ∈ range φ, φ (Q.symm y) = y := fun y hy => Q.right_inv (by simpa [Q] using hy)
  -- a square about the crossing that is read in the annulus
  obtain ⟨r, hr, hrA⟩ : ∃ r > 0, Metric.ball (0 : ℝ × ℝ) r ⊆ φ ⁻¹' range A :=
    Metric.mem_nhds_iff.1 (hφ.continuous.continuousAt.preimage_mem_nhds
      (hA.isOpen_range.mem_nhds (by
        rw [show φ 0 = γ 1 from hγ1.symm]
        exact image_subset_range _ _ h1)))
  let H : ℝ × ℝ → ℝ := fun p => (P.symm (φ p)).2
  have hHc : ContinuousOn H (Metric.ball 0 r) :=
    continuous_snd.comp_continuousOn (P.continuousOn_symm.comp hφ.continuous.continuousOn
      fun p hp => by simpa [P] using hrA hp)
  have hH0 : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r, H p = 0 ↔ p.2 = 0 := fun p hp => by
    rw [← hcore, hPA _ (hrA hp)]
    exact Set.ext_iff.1 hφe p
  -- points of the square on both sides of the annulus
  have h0 : (P.symm (φ 0)).2 = 0 := (hH0 0 (Metric.mem_ball_self hr)).2 rfl
  obtain ⟨s, hs, hsV⟩ : ∃ s > 0, ∀ t : ℝ, |t| ≤ s →
      A ((P.symm (φ 0)).1, t) ∈ φ '' Metric.ball 0 r := by
    have hV : (fun t : ℝ => A ((P.symm (φ 0)).1, t)) ⁻¹' (φ '' Metric.ball 0 r) ∈ 𝓝 0 := by
      refine (hA.continuous.comp (Continuous.prodMk_right _)).continuousAt.preimage_mem_nhds
        ((hφ.isOpenMap _ Metric.isOpen_ball).mem_nhds ?_)
      exact ⟨0, Metric.mem_ball_self hr,
        (hPA _ (hrA (Metric.mem_ball_self hr))).symm.trans (congrArg A (Prod.ext rfl h0))⟩
    obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨s / 2, half_pos hs, fun t ht => hsub ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith
  have hval : ∀ t : ℝ, |t| ≤ s → ∃ p ∈ Metric.ball (0 : ℝ × ℝ) r, H p = t := fun t ht => by
    obtain ⟨p, hp, hpt⟩ := hsV t ht
    exact ⟨p, hp, by simp only [H, hpt, hPs]⟩
  have hup : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r, ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, 0 < p.2 * q.2 →
      0 < H p * H q := fun p hp q hq hpq => by
    have hconv : Convex ℝ {x : ℝ × ℝ | 0 < p.2 * x.2} :=
      convex_halfSpace_gt (p.2 • LinearMap.snd ℝ ℝ ℝ).isLinear 0
    have h2 : p.2 ≠ 0 := left_ne_zero_of_mul hpq.ne'
    exact mul_pos_of_isPreconnected ((convex_ball (0 : ℝ × ℝ) r).inter hconv).isPreconnected
      (hHc.mono inter_subset_left)
      (fun x hx => (hH0 x hx.1).not.2 (right_ne_zero_of_mul hx.2.ne'))
      ⟨hp, mul_self_pos.2 h2⟩ ⟨hq, hpq⟩
  have hdown : ∀ a ∈ Metric.ball (0 : ℝ × ℝ) r, ∀ b ∈ Metric.ball (0 : ℝ × ℝ) r, a.2 * b.2 < 0 →
      H a * H b < 0 := fun a ha b hb hab => by
    obtain ⟨p, hp, hps⟩ := hval s (abs_of_pos hs).le
    obtain ⟨q, hq, hqs⟩ := hval (-s) (by rw [abs_neg, abs_of_pos hs])
    have hH : H p * H q < 0 := by
      rw [hps, hqs]
      exact mul_neg_of_pos_of_neg hs (neg_neg_of_pos hs)
    have hpq : p.2 * q.2 < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => (hup p hp q hq h).not_gt hH) ?_
      exact mul_ne_zero ((hH0 p hp).not.1 (left_ne_zero_of_mul hH.ne))
        ((hH0 q hq).not.1 (right_ne_zero_of_mul hH.ne))
    -- `a` and `b` are on the sides of `p` and `q`
    have key : 0 < H a * H b * (H p * H q) := by
      rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul hab.ne)
        (left_ne_zero_of_mul hpq.ne)) with h2 | h2
      · have h3 := hup a ha q hq (mul_pos_of_mul_neg h2 hpq)
        have h4 := hup b hb p hp (mul_pos_of_mul_neg (by rwa [mul_comm]) h2)
        rw [show H a * H b * (H p * H q) = H a * H q * (H b * H p) by ring]
        exact mul_pos h3 h4
      · have h5 : a.2 * q.2 < 0 := by
          by_contra h6
          have h7 := mul_nonneg h2.le (not_lt.1 h6)
          nlinarith [mul_self_pos.2 (left_ne_zero_of_mul hab.ne)]
        have h3 := hup a ha p hp h2
        have h4 := hup b hb q hq (mul_pos_of_mul_neg (by rwa [mul_comm]) h5)
        rw [show H a * H b * (H p * H q) = H a * H p * (H b * H q) by ring]
        exact mul_pos h3 h4
    exact not_le.1 fun h => (mul_nonpos_of_nonneg_of_nonpos h hH.le).not_gt key
  -- the curve near the crossing
  have h1 : γ (Circle.exp 0) ∈ φ '' Metric.ball 0 r := by
    rw [Circle.exp_zero, hγ1]
    exact ⟨0, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨δ, hδ, hδr⟩ := Metric.mem_nhds_iff.1
    ((hγ.continuous.comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
      ((hφ.isOpenMap _ Metric.isOpen_ball).mem_nhds h1))
  set ε := min δ Real.pi with hε
  have hmem : ∀ t ∈ Ioo (-ε) ε, ∃ p ∈ Metric.ball (0 : ℝ × ℝ) r, φ p = γ (Circle.exp t) :=
    fun t ht => hδr (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      exact ⟨(neg_le_neg (min_le_left _ _)).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩)
  have hexp : ContinuousOn (fun t => γ (Circle.exp t)) (Ioo (-ε) ε) :=
    (hγ.continuous.comp Circle.exp.continuous).continuousOn
  have hQs : ∀ q, Q.symm (φ q) = q := fun q => Q.left_inv (by simp [Q])
  let v : ℝ → ℝ := fun t => (Q.symm (γ (Circle.exp t))).2
  have hv : ∀ t ∈ Ioo (-ε) ε,
      (0, v t) ∈ Metric.ball (0 : ℝ × ℝ) r ∧ φ (0, v t) = γ (Circle.exp t) := fun t ht => by
    obtain ⟨p, hp, hpt⟩ := hmem t ht
    have h2 : p.1 = 0 := (Set.ext_iff.1 hφc p).1 ⟨_, hpt.symm⟩
    have h3 : (0, v t) = p := Prod.ext h2.symm (by simp only [v, ← hpt, hQs])
    rw [h3]
    exact ⟨hp, hpt⟩
  have hvc : ContinuousOn v (Ioo (-ε) ε) :=
    continuous_snd.comp_continuousOn (Q.continuousOn_symm.comp hexp fun t ht => by
      obtain ⟨p, -, hpt⟩ := hmem t ht
      simp only [← hpt]
      simp [Q])
  have hvi : InjOn v (Ioo (-ε) ε) := fun t ht t' ht' h => by
    refine Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by linarith) ?_ ?_ (hγ.injective ?_)
    · exact ⟨by linarith [ht.1, min_le_right δ Real.pi], ht.2.trans_le (min_le_right _ _)⟩
    · exact ⟨by linarith [ht'.1, min_le_right δ Real.pi], ht'.2.trans_le (min_le_right _ _)⟩
    · rw [← (hv t ht).2, ← (hv t' ht').2, h]
  have hε0 : 0 < ε := lt_min hδ Real.pi_pos
  have hv0 : v 0 = 0 := by simp only [v, Circle.exp_zero, hγ1, hQs]
  let u : ℝ → Circle × ℝ := fun t => P.symm (γ (Circle.exp t))
  have hu : ∀ t ∈ Ioo (-ε) ε, (u t).2 = H (0, v t) := fun t ht => by
    simp only [u, H, (hv t ht).2]
  have hur : ∀ t ∈ Ioo (-ε) ε, γ (Circle.exp t) ∈ range A := fun t ht => by
    rw [← (hv t ht).2]
    exact hrA (hv t ht).1
  have huc : ContinuousOn u (Ioo (-ε) ε) := P.continuousOn_symm.comp hexp fun t ht => by
    simpa [P] using hur t ht
  have hsub : Ioo 0 ε ⊆ Ioo (-ε) ε := Ioo_subset_Ioo_left (neg_nonpos.2 hε0.le)
  have hneg : ∀ t ∈ Ioo 0 ε, (u t).2 * (u (-t)).2 < 0 := fun t ht => by
    have h2 : -t ∈ Ioo (-ε) ε := ⟨neg_lt_neg ht.2, by linarith [ht.1, ht.2]⟩
    rw [hu t (hsub ht), hu _ h2]
    exact hdown _ (hv t (hsub ht)).1 _ (hv _ h2).1 (mul_neg_of_injOn hvc hvi hv0 ht)
  refine ⟨ε, u, hε0, huc, fun t ht => hPA _ (hur t ht), ?_, ?_⟩
  · rw [hu 0 ⟨neg_neg_of_pos hε0, hε0⟩, hv0]
    exact (hH0 _ (Metric.mem_ball_self hr)).2 rfl
  · have hsame : ∀ t ∈ Ioo 0 ε, 0 < (u (ε / 2)).2 * (u t).2 := fun t ht =>
      mul_pos_of_isPreconnected isPreconnected_Ioo
        (continuous_snd.comp_continuousOn (huc.mono hsub))
        (fun t ht => left_ne_zero_of_mul (hneg t ht).ne) ⟨half_pos hε0, half_lt_self hε0⟩ ht
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul
      (hneg (ε / 2) ⟨half_pos hε0, half_lt_self hε0⟩).ne) with h2 | h2
    · refine Or.inr fun t ht => ?_
      have h3 := neg_of_mul_pos_right (hsame t ht) h2.le
      exact ⟨h3, pos_of_mul_neg_right (hneg t ht) h3.le⟩
    · refine Or.inl fun t ht => ?_
      have h3 := pos_of_mul_pos_right (hsame t ht) h2.le
      exact ⟨h3, neg_of_mul_neg_right (hneg t ht) h3.le⟩

end FurtherNotions.CutComplex
