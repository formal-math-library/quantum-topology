/-
Homotopies of paths to the centre of a ball carried into a neck.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Hemisphere
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates

/-!
# Homotopies into a neck

A neck replaces the centres of two balls of a three-manifold by a sphere.  A homotopy of paths to
one centre, which meets the first axis of the ball only in the last path, is carried to a homotopy
of paths to the sphere whose ends run along a fixed meridian.

## Main results

* `FurtherNotions.KnotFloer.exists_half_square`.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace N]
  [ChartedSpace E3 N] {i : N → M} {G : ℝ × sphere (0 : E3) 1 → N} {b : Bool → E3 → M} {k : M → N}

/-- The sign of the times on the side of a ball. -/
def timeSign (j : Bool) : ℝ := bif j then 1 else -1

/-- The points of a ball are points of the neck. -/
theorem apply_inverse (h : IsNeck i G b) (hk : ∀ y ∉ G '' ({0} ×ˢ univ), k (i y) = y) (j : Bool)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : sphere (0 : E3) 1) :
    k (b j (t • (v : E3))) = G (timeSign j * t, v) := by
  have h0 : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → k (i (G (x, v))) = G (x, v) := fun x hx hx0 =>
    hk _ (h.notMem_middle hx hx0 v)
  cases j
  · rw [← (h.apply_neck t ht v).2, h0 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      (neg_ne_zero.2 ht.1.ne')]
    simp [timeSign]
  · rw [← (h.apply_neck t ht v).1, h0 _ ⟨by linarith [ht.1], ht.2⟩ ht.1.ne']
    simp [timeSign]

/-- The balls are open. -/
theorem isOpen_image_ball (h : IsNeck i G b) (j : Bool) {r : ℝ} (hr : r ≤ 1) :
    IsOpen (b j '' ball 0 r) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ ball (0 : E3) 1 := ball_subset_ball hr hy
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv
    (((h.contMDiffOn_ball j).contMDiffAt (isOpen_ball.mem_nhds hy')).of_le (by simp))
    (h.bijective_mfderiv_ball j y hy')]
  exact image_mem_map (isOpen_ball.mem_nhds hy)

/-- Points on the same half of the first axis. -/
theorem eq_smul_of_axis {σ : ℝ} (hσ : σ ^ 2 = 1) {y : E3} (hy : y 1 = 0 ∧ y 2 = 0)
    (hy0 : 0 ≤ σ * y 0) {v : sphere (0 : E3) 1} (hv : v.1 1 = 0 ∧ v.1 2 = 0)
    (hv0 : 0 ≤ σ * v.1 0) : y = ‖y‖ • (v : E3) := by
  have h1 : ∀ y : E3, y 1 = 0 ∧ y 2 = 0 → 0 ≤ σ * y 0 → σ * y 0 = ‖y‖ := fun y hy hy0 => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, hy.1, hy.2]
    simp only [Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [← Real.sqrt_sq hy0, mul_pow, hσ, one_mul]
  have h2 := h1 y hy hy0
  have h3 := h1 v hv hv0
  rw [norm_eq_of_mem_sphere] at h3
  ext l
  fin_cases l
  · change y 0 = ‖y‖ * v.1 0
    rw [← h2]
    linear_combination (-y 0) * h3
  · exact hy.1.trans (by simp [hv.1])
  · exact hy.2.trans (by simp [hv.2])

/-- **A homotopy into the neck.**  A homotopy of paths to the centre of a ball, on one side of a
plane, from a path in the plane to a path on the first axis, becomes a homotopy of paths to the
sphere which replaces the centre. -/
theorem exists_half_square [T2Space M] (h : IsNeck i G b)
    (hk : ∀ x ∉ range fun c => b c 0, ContinuousAt k x)
    (hki : ∀ y ∉ G '' ({0} ×ˢ univ), k (i y) = y) (j : Bool) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {H : ℝ × ℝ → M} (hH : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = b j 0)
    (hoff : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ∉ range fun c => b c 0)
    (hball : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ball (0 : E3) 1, H (s, t) = b j y →
      0 ≤ σ * y 0 ∧ (t = 0 → y 0 = 0) ∧ (y 1 = 0 ∧ y 2 = 0 ↔ t = 1))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ F : ℝ × ℝ → N, ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, F (s, 1) = k (H (s, 1))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = k (H (0, t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : sphere (0 : E3) 1,
        v.1 = !₂[σ * √(1 - (1 - t) ^ 2), 1 - t, 0] → F (1, t) = G (0, v)) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (s < 1 ∧ F (s, t) = k (H (s, t))) ∨
        ∃ x ∈ Ioo (-ρ) ρ, ∃ v : sphere (0 : E3) 1, F (s, t) = G (x, v) ∧ 0 ≤ σ * v.1 0 ∧
          (t = 0 → v.1 0 = 0) ∧ (v.1 1 = 0 ∧ v.1 2 = 0 ↔ t = 1) := by
  classical
  -- near the end the homotopy runs in a small ball
  obtain ⟨s₁, hs₁, hO⟩ : ∃ s₁ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1,
      H (s, t) ∈ b j '' ball 0 ρ := by
    have hK : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ H ⁻¹' (b j '' ball 0 ρ)ᶜ) :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
        (hH.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
          (isOpen_image_ball h j hρ.2.le).isClosed_compl) inter_subset_left
    have h1 : (Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ H ⁻¹' (b j '' ball 0 ρ)ᶜ))ᶜ ∈
        𝓝 (1 : ℝ) := by
      refine (hK.image continuous_fst).isClosed.isOpen_compl.mem_nhds ?_
      rintro ⟨⟨s, t⟩, ⟨hst, h2⟩, rfl⟩
      exact h2 ⟨0, mem_ball_self hρ.1, (hend t hst.2).symm⟩
    obtain ⟨l, u, hlu, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
    have h3 := le_max_left (1 / 2) ((l + 1) / 2)
    have h4 := le_max_right (1 / 2) ((l + 1) / 2)
    refine ⟨max (1 / 2) ((l + 1) / 2), ⟨by linarith, max_lt (by norm_num) (by linarith [hlu.1])⟩,
      fun s hs t ht => by_contra fun h5 => ?_⟩
    exact h2 (a := s) ⟨by linarith [hs.1, hlu.1], by linarith [hs.2, hlu.2]⟩
      ⟨(s, t), ⟨⟨⟨by linarith [hs.1], hs.2⟩, ht⟩, h5⟩, rfl⟩
  have hclo : closedBall (0 : E3) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
  let Y : ℝ × ℝ → E3 := fun p => invFunOn (b j) (closedBall 0 ρ) (H p)
  have hYc : ContinuousOn Y (Icc s₁ 1 ×ˢ Icc 0 1) :=
    (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _)
      ((h.contMDiffOn_ball j).continuousOn.mono hclo) ((h.injOn_ball j).mono hclo)).comp
        (hH.mono (prod_mono (Icc_subset_Icc_left hs₁.1.le) le_rfl))
        fun p hp => image_mono ball_subset_closedBall (hO _ hp.1 _ hp.2)
  have hY : ∀ s ∈ Icc s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Y (s, t) ∈ ball 0 ρ ∧ H (s, t) = b j (Y (s, t)) := by
    intro s hs t ht
    obtain ⟨y, hy, hyH⟩ := hO s hs t ht
    have h1 : ∃ y ∈ closedBall (0 : E3) ρ, b j y = H (s, t) := ⟨y, ball_subset_closedBall hy, hyH⟩
    have h2 : Y (s, t) = y := h.injOn_ball j (hclo (invFunOn_mem h1)) (ball_subset_ball hρ.2.le hy)
      ((invFunOn_eq h1).trans hyH.symm)
    exact ⟨h2 ▸ hy, (invFunOn_eq h1).symm⟩
  have hYb : ∀ s ∈ Icc s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1, Y (s, t) ∈ ball 0 1 := fun s hs t ht =>
    ball_subset_ball hρ.2.le (hY s hs t ht).1
  have hY1 : ∀ t ∈ Icc (0 : ℝ) 1, Y (1, t) = 0 := fun t ht =>
    h.injOn_ball j (hYb 1 ⟨hs₁.2.le, le_rfl⟩ t ht) (mem_ball_self one_pos)
      ((hY 1 ⟨hs₁.2.le, le_rfl⟩ t ht).2.symm.trans (hend t ht))
  have hY0 : ∀ s ∈ Ico s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1, Y (s, t) ≠ 0 := fun s hs t ht h1 => by
    refine hoff s ⟨hs₁.1.le.trans hs.1, hs.2⟩ t ht ⟨j, ?_⟩
    rw [(hY s ⟨hs.1, hs.2.le⟩ t ht).2, h1]
  have hs₁' : s₁ ∈ Icc s₁ 1 := ⟨le_rfl, hs₁.2.le⟩
  -- the directions at the start of the last part
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, Y (s₁, t) ≠ 0 := fun t ht => hY0 s₁ ⟨le_rfl, hs₁.2⟩ t ht
  let u : ℝ → sphere (0 : E3) 1 := fun t =>
    if h : Y (s₁, t) = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
    else ⟨‖Y (s₁, t)‖⁻¹ • Y (s₁, t), by simp [norm_smul, h]⟩
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, (u t).1 = ‖Y (s₁, t)‖⁻¹ • Y (s₁, t) := fun t ht =>
    congrArg Subtype.val (dif_neg (hne t ht))
  have huc : ContinuousOn u (Icc 0 1) := by
    have h1 : ContinuousOn (fun t => Y (s₁, t)) (Icc 0 1) :=
      hYc.comp (by fun_prop) fun t ht => ⟨hs₁', ht⟩
    exact IsInducing.subtypeVal.continuousOn_iff.2
      (((h1.norm.inv₀ fun t ht => norm_ne_zero_iff.2 (hne t ht)).smul h1).congr hu)
  have hb : ∀ s ∈ Ico s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * Y (s, t) 0 ∧ (t = 0 → Y (s, t) 0 = 0) ∧
      (Y (s, t) 1 = 0 ∧ Y (s, t) 2 = 0 ↔ t = 1) := fun s hs t ht =>
    hball s ⟨hs₁.1.trans_le hs.1, hs.2⟩ t ht _ (hYb s ⟨hs.1, hs.2.le⟩ t ht)
      (hY s ⟨hs.1, hs.2.le⟩ t ht).2
  have hu1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (u t).1 0 ∧ (t = 0 → (u t).1 0 = 0) ∧
      ((u t).1 1 = 0 ∧ (u t).1 2 = 0 ↔ t = 1) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hb s₁ ⟨le_rfl, hs₁.2⟩ t ht
    have h4 := inv_pos.2 (norm_pos_iff.2 (hne t ht))
    rw [hu t ht]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_eq_zero, h4.ne', false_or]
    exact ⟨by rw [mul_left_comm]; exact mul_nonneg h4.le h1, h2, h3⟩
  obtain ⟨V, hV, hV1, hV2⟩ := exists_hemisphere_square hσ huc
    ((hu1 0 (left_mem_Icc.2 zero_le_one)).2.1 rfl)
    ((hu1 1 (right_mem_Icc.2 zero_le_one)).2.2.2 rfl) (fun t ht => (hu1 t ht).1)
    fun t ht h1 => ht.2.ne ((hu1 t (Ico_subset_Icc_self ht)).2.2.1 h1)
  -- the homotopy
  let F : ℝ × ℝ → N := fun p => if p.1 ≤ s₁ then k (H p)
    else G (timeSign j * ‖Y p‖, V ((p.1 - s₁) / (1 - s₁), p.2))
  have hF1 : ∀ p : ℝ × ℝ, p.1 ≤ s₁ → F p = k (H p) := fun p hp => if_pos hp
  have hF2 : ∀ s ∈ Icc s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, t) = G (timeSign j * ‖Y (s, t)‖, V ((s - s₁) / (1 - s₁), t)) := by
    intro s hs t ht
    rcases hs.1.eq_or_lt with rfl | h1
    · have h1 := norm_pos_iff.2 (hne t ht)
      have h2 : Y (s₁, t) = ‖Y (s₁, t)‖ • (u t).1 := by
        rw [hu t ht, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
      rw [hF1 _ le_rfl, (hY s₁ hs t ht).2, sub_self, zero_div, (hV1 t ht).1]
      conv_lhs => rw [h2]
      exact apply_inverse h hki j ⟨h1, mem_ball_zero_iff.1 (hYb s₁ hs t ht)⟩ (u t)
    · exact if_neg (not_le.2 h1)
  have hq : ∀ s ∈ Icc s₁ 1, (s - s₁) / (1 - s₁) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hs₁.2.le),
      (div_le_one (sub_pos.2 hs₁.2)).2 (by linarith [hs.2])⟩
  have hx : ∀ s ∈ Icc s₁ 1, ∀ t ∈ Icc (0 : ℝ) 1, timeSign j * ‖Y (s, t)‖ ∈ Ioo (-ρ) ρ :=
    fun s hs t ht => by
      have h1 := mem_ball_zero_iff.1 (hY s hs t ht).1
      have h2 := norm_nonneg (Y (s, t))
      cases j
      · exact ⟨by simp [timeSign, h1], by simp [timeSign]; linarith [hρ.1]⟩
      · exact ⟨by simp [timeSign]; linarith [hρ.1], by simp [timeSign, h1]⟩
  refine ⟨F, ?_, fun s hs => ?_, fun t _ => hF1 _ hs₁.1.le, fun t ht v hv => ?_,
    fun s hs t ht => ?_⟩
  · have h1 : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆
        Icc 0 s₁ ×ˢ Icc (0 : ℝ) 1 ∪ Icc s₁ 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp =>
      (le_total p.1 s₁).imp (fun h => ⟨⟨hp.1.1, h⟩, hp.2⟩) fun h => ⟨⟨h, hp.1.2⟩, hp.2⟩
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)) h1
    · exact ContinuousOn.congr (fun p hp => (hk _ (hoff p.1 ⟨hp.1.1, hp.1.2.trans_lt hs₁.2⟩ p.2
        hp.2)).comp_continuousWithinAt ((hH.mono (prod_mono (Icc_subset_Icc_right hs₁.2.le) le_rfl))
          p hp)) fun p hp => hF1 p hp.1.2
    · refine ContinuousOn.congr (h.contMDiffOn_neck.continuousOn.comp
        ((continuousOn_const.mul hYc.norm).prodMk (hV.comp_continuousOn
          (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 - s₁) / (1 - s₁), p.2)).continuousOn))
        fun p hp => ⟨?_, mem_univ _⟩) fun p hp => hF2 p.1 hp.1 p.2 hp.2
      exact Ioo_subset_Ioo (neg_le_neg hρ.2.le) hρ.2.le (hx p.1 hp.1 p.2 hp.2)
  · rcases le_or_gt s s₁ with h1 | h1
    · exact hF1 _ h1
    · have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      have h2 : s ∈ Icc s₁ 1 := ⟨h1.le, hs.2.le⟩
      obtain ⟨h3, -, h4⟩ := hb s ⟨h1.le, hs.2⟩ 1 ht
      obtain ⟨h5, h6⟩ := (hV2 _ (hq s h2)).2 1 ht
      rw [hF2 s h2 1 ht, (hY s h2 1 ht).2]
      conv_rhs => rw [eq_smul_of_axis hσ (h4.2 rfl) h3 (h6.2 rfl) h5]
      exact (apply_inverse h hki j ⟨norm_pos_iff.2 (hY0 s ⟨h1.le, hs.2⟩ 1 ht),
        mem_ball_zero_iff.1 (hYb s h2 1 ht)⟩ _).symm
  · rw [hF2 1 ⟨hs₁.2.le, le_rfl⟩ t ht, hY1 t ht, norm_zero, mul_zero,
      div_self (sub_pos.2 hs₁.2).ne']
    exact congrArg (fun v => G (0, v)) (Subtype.ext ((hV1 t ht).2.trans hv.symm))
  · rcases le_or_gt s s₁ with h1 | h1
    · exact Or.inl ⟨h1.trans_lt hs₁.2, hF1 _ h1⟩
    · have h2 : s ∈ Icc s₁ 1 := ⟨h1.le, hs.2⟩
      obtain ⟨h3, h4⟩ := hV2 _ (hq s h2)
      exact Or.inr ⟨_, hx s h2 t ht, _, hF2 s h2 t ht, (h4 t ht).1, fun h => h ▸ h3, (h4 t ht).2⟩

end FurtherNotions.KnotFloer
