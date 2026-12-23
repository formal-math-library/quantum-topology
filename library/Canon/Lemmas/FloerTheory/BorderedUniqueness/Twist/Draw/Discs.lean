/-
The new faces in a fingered twisted collar as plane sets.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Pieces

/-!
# The discs and the parts of the face of the base point

The pieces of the window are open discs, the parts of the face of the base point are open and
connected, and each of the latter meets the inside of the foot below the loop or the image of the
cell at the tip.  Small quarters at some crossings lie in them.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.pieces_disc`: the pieces are open discs.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.baseParts_meet`: where the other parts are
  joined to the rest.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.eventually_squarePiece`: a small quarter.
-/

open Set Topology Filter

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {n R : ℕ} {θ : ℕ → ℝ}

/-- A set bounded by two graphs over the second axis is a disc. -/
theorem nonempty_homeomorph_swap_between {a b : ℝ} {l r : ℝ → ℝ} (hab : a < b) (hl : Continuous l)
    (hr : Continuous r) (h : ∀ x ∈ Ioo a b, l x < r x) :
    Nonempty (Prod.swap ⁻¹' between a b l r ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨e⟩ := nonempty_homeomorph_between hab hl hr h
  exact ⟨(((Homeomorph.prodComm ℝ ℝ).image (between a b l r)).trans
    (Homeomorph.setCongr (congrFun image_swap_eq_preimage_swap _))).symm.trans e⟩

namespace IsKnots

variable (h : IsKnots n R θ)
include h

/-- The sides of the foot. -/
theorem farT_lt_min {Y : ℝ} (hY : Y ∈ Ioo (-(1 / 2)) (min (farH n R θ (θ 1)) (top n R θ))) :
    farT n R θ Y < min (nearT n R θ Y) (1 + θ 1) := by
  obtain ⟨hf, hT⟩ := lt_min_iff.1 hY.2
  refine lt_min (h.farT_lt_nearT hT.le) ?_
  by_cases q : farH n R θ (θ 1) ≤ top n R θ
  · have := h.strictMono_farT hf
    rw [h.farT_farH h.theta_one_mem (q.trans h.top_mem.2.le)] at this
    linarith
  · have := h.strictMono_farT hT
    rw [h.farT_top] at this
    have hlt : tip n R θ - width n R θ < θ 1 := by
      by_contra! hc
      exact q ((h.monotone_farH hc).trans h.farH_tip.le)
    linarith

/-- The sides of the square at the root. -/
theorem nearT_lt_min {Y : ℝ} (hY : Y ∈ Ioo 0 (min (nearH n R θ (θ 1)) (1 / 2))) :
    nearT n R θ Y < min (1 + θ 1) (1 + turned Y) := by
  obtain ⟨hN, hh⟩ := lt_min_iff.1 hY.2
  refine lt_min ?_ (h.nearT_lt hY.1.le)
  linarith [h.nearT_lt_of_lt_nearH h.theta_one_mem hY.1.le hh.le hN]

theorem zero_lt_min_nearH : 0 < min (nearH n R θ (θ 1)) (1 / 2) := by
  refine lt_min ?_ (by norm_num)
  exact (copyH_pos h.theta_one_mem.1).trans (h.copyH_lt_nearH_lt_farH h.theta_one_mem).1

/-- Inside an interval of the next period the copy is below the near side. -/
theorem copyH_lt_nearH_of_mem {k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (1 + θ k) (1 + θ (k + 1))) : copyH (t - 1) < nearH n R θ (t - 1) :=
  (h.copyH_lt_nearH_lt_farH (h.translate_mem_Icc hk ht)).1

/-- **The pieces are open discs.** -/
theorem pieces_disc {S : Set (ℝ × ℝ)} (hS : S ∈ pieces n R θ) :
    IsOpen S ∧ IsPreconnected S ∧ Nonempty (S ≃ₜ Metric.ball (0 : ℂ) 1) := by
  rcases hS with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · replace hk : k < n := hk
    have hlr : ∀ t ∈ Ioo (θ k) (θ (k + 1)), (0 : ℝ) < copyH t := fun t ht =>
      copyH_pos (h.Ioo_subset_Icc hk.le ht).1
    exact ⟨isOpen_between continuous_const continuous_copyH,
      isPreconnected_between continuous_const continuous_copyH hlr,
      nonempty_homeomorph_between (h.apply_lt (Nat.lt_succ_self k) (by omega))
        continuous_const continuous_copyH hlr⟩
  · replace hk : k < R := hk
    have hkn : k ≤ n := hk.le.trans h.le
    by_cases e : k = 0
    · rw [show squarePiece n R θ k = _ from if_pos e]
      exact ⟨isOpen_preimage_swap (isOpen_between (by fun_prop) (by fun_prop)),
        isPreconnected_preimage_swap (isPreconnected_between (by fun_prop) (by fun_prop)
          fun Y hY => h.nearT_lt_min hY),
        nonempty_homeomorph_swap_between h.zero_lt_min_nearH (by fun_prop) (by fun_prop)
          fun Y hY => h.nearT_lt_min hY⟩
    · rw [show squarePiece n R θ k = _ from if_neg e]
      have hlr : ∀ t ∈ Ioo (1 + θ k) (1 + θ (k + 1)), copyH (t - 1) < nearH n R θ (t - 1) :=
        fun t ht => h.copyH_lt_nearH_of_mem hkn ht
      exact ⟨isOpen_between (by fun_prop) (by fun_prop),
        isPreconnected_between (by fun_prop) (by fun_prop) hlr,
        nonempty_homeomorph_between
          (by linarith [h.apply_lt (Nat.lt_succ_self k) (show k + 1 ≤ n + 1 by omega)])
          (by fun_prop) (by fun_prop) hlr⟩
  · obtain ⟨hk1, hk2⟩ := hk
    have hkn : k ≤ n := hk2.trans h.le
    obtain ⟨hw, -, -, h3, -⟩ := h.margins
    have hlr : ∀ t ∈ Ioo (1 + θ k) (1 + min (θ (k + 1)) (tip n R θ + width n R θ)),
        nearH n R θ (t - 1) < min (farH n R θ (t - 1)) (top n R θ) := fun t ht => by
      obtain ⟨a, b⟩ := ht
      rw [← lt_sub_iff_add_lt'] at a
      rw [← sub_lt_iff_lt_add', lt_min_iff] at b
      exact lt_min (h.copyH_lt_nearH_lt_farH (h.Ioo_subset_Icc hkn ⟨a, b.1⟩)).2
        (h.nearH_lt_top b.2)
    refine ⟨isOpen_between (by fun_prop) (by fun_prop),
      isPreconnected_between (by fun_prop) (by fun_prop) hlr,
      nonempty_homeomorph_between ?_ (by fun_prop) (by fun_prop) hlr⟩
    have := h.apply_lt (Nat.lt_succ_self k) (show k + 1 ≤ n + 1 by omega)
    have := h.apply_le hk2 (h.le.trans (Nat.le_succ n))
    have : θ k < min (θ (k + 1)) (tip n R θ + width n R θ) := lt_min (by linarith) (by linarith)
    linarith

/-- The parts of the face of the base point are open and connected. -/
theorem baseParts_open {S : Set (ℝ × ℝ)} (hS : S ∈ baseParts n R θ) :
    IsOpen S ∧ IsPreconnected S := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
  rcases hS with rfl | rfl | ⟨hR, rfl | rfl⟩ | ⟨hR, e, rfl⟩
  · exact ⟨isOpen_preimage_swap (isOpen_between (by fun_prop) (by fun_prop)),
      isPreconnected_preimage_swap (isPreconnected_between (by fun_prop) (by fun_prop)
        fun Y hY => h.farT_lt_min hY)⟩
  · unfold squarePiece
    split_ifs with e
    · exact ⟨isOpen_preimage_swap (isOpen_between (by fun_prop) (by fun_prop)),
        isPreconnected_preimage_swap (isPreconnected_between (by fun_prop) (by fun_prop)
          fun Y hY => h.nearT_lt_min hY)⟩
    · exact ⟨isOpen_between (by fun_prop) (by fun_prop),
        isPreconnected_between (by fun_prop) (by fun_prop)
          fun t ht => h.copyH_lt_nearH_of_mem h.le ht⟩
  · refine ⟨isOpen_preimage_swap (isOpen_between (by fun_prop) (by fun_prop)),
      isPreconnected_preimage_swap (isPreconnected_between (by fun_prop) (by fun_prop)
        fun Y hY => max_lt (lt_min ?_ ?_) (lt_min ?_ ?_))⟩
    · exact (h.lt_farT hY.1.le).2
    · linarith [h.apply_last_lt_one, h.apply_one_pos]
    · exact (h.lt_farT hY.1.le).1
    · linarith [turned_le_one Y, h.apply_one_pos]
  · refine ⟨isOpen_preimage_swap (isOpen_between (by fun_prop) (by fun_prop)),
      isPreconnected_preimage_swap (isPreconnected_between (by fun_prop) (by fun_prop)
        fun Y _ => max_lt (lt_min ?_ ?_) (lt_min ?_ ?_))⟩
    · linarith [h.apply_last_lt_one, h.apply_one_pos]
    · linarith [h.apply_last_lt_one, turned_nonneg Y]
    · linarith [turned_le_one Y, h.apply_one_pos]
    · linarith
  · exact ⟨isOpen_between (by fun_prop) continuous_const,
      isPreconnected_between (by fun_prop) continuous_const fun t ht =>
        (h.farH_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩).2⟩

/-- The square before the tip meets the image of that cell, when the finger passes no crossing. -/
theorem squarePiece_zero_meet (hR : R = 0) :
    ∃ p ∈ cellImage n R θ 0, (p.1 + 1, p.2) ∈ squarePiece n R θ 0 := by
  subst hR
  obtain ⟨hw, -, -, -, h4, -⟩ := h.margins
  have hf := h.firstH_mem
  have h1 := h.apply_one_pos
  have hc := h.copyH_lt_nearH_lt_farH h.theta_one_mem
  have htopN : top n 0 θ < nearH n 0 θ (θ 1) := h.top_lt_nearH (by
    simp only [zero_add] at h4
    linarith)
  have hfN : firstH n θ < nearH n 0 θ (θ 1) := by
    unfold firstH
    split_ifs
    exacts [(copyH_pos h1.le).trans hc.1, hc.1]
  obtain ⟨Y, hYl, hYr⟩ := exists_between (lt_min (max_lt htopN hfN)
    (max_lt h.top_mem.2 hf.2) : max (top n 0 θ) (firstH n θ) < min (nearH n 0 θ (θ 1)) (1 / 2))
  obtain ⟨hYT, hYf⟩ := max_lt_iff.1 hYl
  have hY0 : 0 < Y := by linarith [h.top_mem.1]
  have hY : Y ∈ Ioo 0 (min (nearH n 0 θ (θ 1)) (1 / 2)) := ⟨hY0, hYr⟩
  set a := leftT n θ Y
  set b := rightT n 0 θ Y with hb
  have hab : a < b := h.left_lt_right hY0
  have hbn : nearT n 0 θ Y - 1 < b := by
    rw [hb, rightT, if_pos rfl]
    obtain ⟨q1, q2⟩ := lt_min_iff.1 (h.nearT_lt_min hY)
    exact lt_min (by linarith) (by linarith)
  have hcont : ∀ᶠ t in 𝓝[<] b, valley n 0 θ (affine a b 0 (θ 1) t) < Y := by
    have hv : Continuous fun t => valley n 0 θ (affine a b 0 (θ 1) t) := by
      simp only [valley, if_pos, affine]
      fun_prop
    refine mem_nhdsWithin_of_mem_nhds (hv.tendsto b |>.eventually_lt_const ?_)
    show valley n 0 θ (affine a b 0 (θ 1) b) < Y
    rw [affine_right hab, valley, if_pos rfl, div_self h1.ne']
    have h2 : (θ 1 - θ 1) / (θ 1 * (width n 0 θ / 2)) = 0 := by simp
    rw [h2, min_eq_right (div_nonneg h1.le (mul_nonneg h1.le hw.le)), min_eq_right zero_le_one]
    simp [hYf, hf.1]
  obtain ⟨t, hv, ht, htb⟩ := (hcont.and (Ioo_mem_nhdsLT (max_lt hab hbn))).exists
  obtain ⟨hta, htn⟩ := max_lt_iff.1 ht
  have hmem : (t, Y).1 ∈ Ioo (dstL n θ 0 (t, Y).2) (dstR n 0 θ 0 (t, Y).2) := by
    simp only [dstL, dstR, if_pos, mem_Ioo]
    exact ⟨hta, htb⟩
  have hs := h.sourceT_mem (Nat.zero_le n) hmem
  have hY1 : Y < 1 := by linarith [(lt_min_iff.1 hYr).2]
  refine ⟨(t, Y), ⟨⟨hY0, hY1⟩, hmem, ?_⟩, ?_⟩
  · rw [foot, if_pos hs.2.le]
    simpa [sourceT, srcL, srcR, dstL, dstR, startT, stopT] using hv
  · rw [squarePiece, if_pos rfl]
    rw [hb, rightT, if_pos rfl, lt_min_iff] at htb
    exact ⟨hY, show nearT n 0 θ Y < t + 1 by linarith,
      show t + 1 < min (1 + θ 1) (1 + turned Y) from lt_min (by linarith) (by linarith)⟩

/-- **The parts are joined to the rest.** -/
theorem baseParts_meet {S : Set (ℝ × ℝ)} (hS : S ∈ baseParts n R θ) :
    (∃ p ∈ S, p.2 < 0) ∨ ∃ p ∈ cellImage n R θ R, (p.1 + 1, p.2) ∈ S := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.margins
  have hT := h.top_mem
  rcases hS with rfl | rfl | ⟨hR, rfl | rfl⟩ | ⟨hR, e, rfl⟩
  · left
    have hY : (-(1 / 4) : ℝ) ∈ Ioo (-(1 / 2)) (min (farH n R θ (θ 1)) (top n R θ)) :=
      ⟨by norm_num, lt_min (by linarith [(h.farH_mem h.theta_one_mem).1]) (by linarith [hT.1])⟩
    obtain ⟨t, ht⟩ := exists_between (h.farT_lt_min hY)
    exact ⟨(t, -(1 / 4)), ⟨hY, ht⟩, by norm_num⟩
  · right
    rcases Nat.eq_zero_or_pos R with hR | hR
    · obtain ⟨p, hp, hp'⟩ := h.squarePiece_zero_meet hR
      subst hR
      exact ⟨p, hp, hp'⟩
    have hne : R ≠ 0 := by omega
    obtain ⟨t, htl, htr⟩ : ∃ t, mark n R θ < t ∧ t < θ (R + 1) := exists_between h.mark_lt
    have htip : tip n R θ + width n R θ < t := h.tip_add_le_mark.trans_lt htl
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc := h.copyH_lt_nearH_lt_farH htI
    obtain ⟨Y, hYl, hYr⟩ := exists_between (max_lt (h.top_lt_nearH htip) hc.1)
    obtain ⟨hYT, hYc⟩ := max_lt_iff.1 hYl
    have hY : Y ∈ Ioo (0 : ℝ) 1 :=
      ⟨(copyH_pos htI.1).trans hYc, hYr.trans (hc.2.trans (h.farH_mem htI).2)⟩
    refine ⟨(t, Y), ?_, ?_⟩
    · rcases h.le.lt_or_eq with q | q
      · refine h.mem_cellImage_of hR q hY ⟨by linarith, htr⟩ (max_lt ?_ ?_)
        · exact (copyH_le_copyH (min_le_left _ _)).trans_lt hYc
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt hYT
      · subst q
        refine h.mem_cellImage_last hR hY (by linarith) ?_ fun _ => hYT
        exact (lt_turned_iff ⟨htI.1, by rw [h.succ_last] at htr; exact htr⟩).2 hYc
    · rw [squarePiece, if_neg hne]
      simp only [between, mem_ofPred_eq, add_sub_cancel_right, mem_Ioo]
      exact ⟨⟨by linarith, by linarith⟩, hYc, hYr⟩
  all_goals right
  · subst hR
    have hρ : turned (3 / 4) = 1 := turned_of_ge (by norm_num)
    have hlf := (h.lt_farT (y := 3 / 4) (by norm_num)).1
    rw [hρ] at hlf
    obtain ⟨t, ht0, ht1⟩ : ∃ t, (0 : ℝ) < t ∧ t < min (farT n 0 θ (3 / 4) - 1) (θ 1) :=
      exists_between (lt_min (by linarith) h.apply_one_pos)
    obtain ⟨htF, htθ⟩ := lt_min_iff.1 ht1
    have hmem : (t, (3 / 4 : ℝ)).1 ∈
        Ioo (dstL n θ 0 (t, (3 / 4 : ℝ)).2) (dstR n 0 θ 0 (t, (3 / 4 : ℝ)).2) := by
      simp only [dstL, dstR, if_pos, leftT, rightT, hρ, mem_Ioo, lt_min_iff]
      rw [max_eq_right h.apply_last_lt_one.le]
      exact ⟨by linarith, htθ, by linarith [(h.theta_one_mem).2]⟩
    refine ⟨(t, 3 / 4), ⟨⟨by norm_num, by norm_num⟩, hmem, ?_⟩, ?_⟩
    · have := (h.foot_mem
        (h.Ioo_subset_Icc (Nat.zero_le n) (h.sourceT_mem (Nat.zero_le n) hmem)).1).2
      simp only at this ⊢
      linarith
    · refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp only [Prod.fst_swap, Prod.snd_swap, hρ]
      · rw [max_eq_right h.apply_last_lt_one.le]; linarith
      · exact lt_min (by linarith) (by linarith)
  · subst hR
    have hρ : turned (3 / 4) = 1 := turned_of_ge (by norm_num)
    obtain ⟨t, ht0, ht1⟩ : ∃ t, (0 : ℝ) < t ∧ t < θ 1 := exists_between h.apply_one_pos
    have hmem : (t, (3 / 4 : ℝ)).1 ∈
        Ioo (dstL n θ 0 (t, (3 / 4 : ℝ)).2) (dstR n 0 θ 0 (t, (3 / 4 : ℝ)).2) := by
      simp only [dstL, dstR, if_pos, leftT, rightT, hρ, mem_Ioo, lt_min_iff]
      rw [max_eq_right h.apply_last_lt_one.le]
      exact ⟨by linarith, ht1, by linarith [(h.theta_one_mem).2]⟩
    refine ⟨(t, 3 / 4), ⟨⟨by norm_num, by norm_num⟩, hmem, ?_⟩, ?_⟩
    · have := (h.foot_mem
        (h.Ioo_subset_Icc (Nat.zero_le n) (h.sourceT_mem (Nat.zero_le n) hmem)).1).2
      simp only at this ⊢
      linarith
    · refine ⟨⟨by simp only [Prod.fst_swap]; linarith [hT.2], by norm_num⟩, ?_, ?_⟩ <;>
        simp only [Prod.fst_swap, Prod.snd_swap, hρ]
      · rw [max_eq_right h.apply_last_lt_one.le]; linarith
      · exact lt_min (by linarith) (by linarith [h.theta_one_mem.2])
  · subst e
    obtain ⟨t, ht0, ht1⟩ : ∃ t, θ R < t ∧ t < tip R R θ - width R R θ :=
      exists_between (by linarith)
    refine ⟨(t, 3 / 4), h.mem_cellImage_last hR ⟨by norm_num, by norm_num⟩ ht0 ?_ fun _ => ?_, ?_⟩
    · simp only
      rw [turned_of_ge (by norm_num)]
      linarith
    · simp only; linarith [hT.2]
    · refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, ?_, by norm_num⟩
      show farH R R θ (t + 1 - 1) < 3 / 4
      rw [add_sub_cancel_right]
      have := (h.monotone_farH ht1.le).trans_eq h.farH_tip
      linarith [hT.2]

/-! ### Small quarters -/

/-- Above the loop after a crossing is the piece below the copy. -/
theorem eventually_lowerPiece {k : ℕ} (hk : k < n) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), (θ k + e, e) ∈ lowerPiece θ k := by
  have h0 := (h.mem_Icc (hk.le.trans (Nat.le_succ n))).1
  have hd := h.apply_lt (Nat.lt_succ_self k) (show k + 1 ≤ n + 1 by omega)
  have hpos : (0 : ℝ) < min (θ (k + 1) - θ k) (1 / 4) := lt_min (sub_pos.2 hd) (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT hpos] with e he
  obtain ⟨a, b⟩ := lt_min_iff.1 he.2
  refine ⟨⟨by simp only; linarith [he.1], by simp only; linarith⟩, he.1, ?_⟩
  show e < copyH (θ k + e)
  unfold copyH
  linarith [he.1]

/-- Under the near side before a crossing of the finger is the square. -/
theorem eventually_squarePiece {k : ℕ} (hk : k < R) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    (1 + (θ (k + 1) - e), nearH n R θ (θ (k + 1) - e) - e) ∈ squarePiece n R θ k := by
  have hk1 : k + 1 ≤ n + 1 := by linarith [hk.le.trans h.le]
  have h0 := (h.mem_Icc (show k ≤ n + 1 by omega)).1
  have hd := h.apply_lt (Nat.lt_succ_self k) hk1
  have ht1 : θ (k + 1) < 1 :=
    (h.apply_le (hk.trans_le h.le) (Nat.le_succ n)).trans_lt h.apply_last_lt_one
  have hI : θ (k + 1) ∈ Icc (0 : ℝ) 1 := h.mem_Icc hk1
  have hc := h.copyH_lt_nearH_lt_farH hI
  have hcont : Continuous fun e => nearH n R θ (θ (k + 1) - e) - e - copyH (θ (k + 1) - e) := by
    fun_prop
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hd), mem_nhdsWithin_of_mem_nhds
    ((hcont.tendsto 0).eventually_const_lt (u := 0) (by simpa using hc.1))] with e he hce
  set t := θ (k + 1) - e
  set Y := nearH n R θ t - e
  have htk : θ k < t := by simp only [t]; linarith [he.2]
  have htl : t < θ (k + 1) := by simp only [t]; linarith [he.1]
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hYN : Y < nearH n R θ t := by simp only [Y]; linarith [he.1]
  have hYc : copyH t < Y := by simp only [Y, t] at hce ⊢; linarith
  unfold squarePiece
  split_ifs with q
  · subst q
    have hY0 : 0 < Y := (copyH_pos htI.1).trans hYc
    have hY1 : Y < nearH n R θ (θ 1) := hYN.trans_le (h.monotone_nearH htl.le)
    have hY2 : Y < 1 / 2 := hY1.trans
      (((h.copyH_lt_nearH_lt_farH h.theta_one_mem).2.trans_le (h.farH_le_top hk)).trans
        h.top_mem.2)
    refine ⟨⟨hY0, lt_min hY1 hY2⟩, ?_, ?_⟩ <;> simp only [Prod.fst_swap, Prod.snd_swap]
    · linarith [h.nearT_lt_of_lt_nearH htI hY0.le hY2.le hYN]
    · exact lt_min (by simp only [zero_add] at htl; linarith)
        (by linarith [(lt_turned_iff ⟨htI.1, htl.trans ht1⟩).2 hYc])
  · simp only [between, mem_ofPred_eq, add_sub_cancel_left, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, hYc, hYN⟩

/-- Above the near side after a crossing is the strip of the finger. -/
theorem eventually_stripPiece {k : ℕ} (hk : k ≤ R) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    (1 + (θ k + e), nearH n R θ (θ k + e) + e) ∈ stripPiece n R θ k := by
  obtain ⟨hw, -, -, h3, -⟩ := h.margins
  have hd := h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ (hk.trans h.le))
  have hkR := h.apply_le hk (h.le.trans (Nat.le_succ n))
  have hI := h.mem_Icc (hk.trans (h.le.trans (Nat.le_succ n)))
  have hc := h.copyH_lt_nearH_lt_farH hI
  have hN : nearH n R θ (θ k) < top n R θ := h.nearH_lt_top (by linarith)
  have hcont : Continuous fun e =>
      min (farH n R θ (θ k + e)) (top n R θ) - (nearH n R θ (θ k + e) + e) := by fun_prop
  filter_upwards [Ioo_mem_nhdsGT
    (lt_min (sub_pos.2 hd) (show 0 < tip n R θ + width n R θ - θ k by linarith)),
    mem_nhdsWithin_of_mem_nhds ((hcont.tendsto 0).eventually_const_lt (u := 0)
      (by simpa using lt_min hc.2 hN))] with e he hce
  obtain ⟨a, b⟩ := lt_min_iff.1 he.2
  simp only [stripPiece, between, mem_ofPred_eq, add_sub_cancel_left, mem_Ioo]
  have hlt : θ k + e < min (θ (k + 1)) (tip n R θ + width n R θ) :=
    lt_min (lt_sub_iff_add_lt'.1 a) (lt_sub_iff_add_lt'.1 b)
  exact ⟨⟨by linarith [he.1], by linarith⟩, by linarith [he.1], by linarith⟩

/-- Above the copy after the last crossing that the finger passes is the square at the tip. -/
theorem eventually_squarePiece_tip (hR : 1 ≤ R) : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    (1 + (θ R + e), copyH (θ R + e) + e) ∈ squarePiece n R θ R := by
  have hd := h.apply_lt (Nat.lt_succ_self R) (Nat.succ_le_succ h.le)
  have hI := h.mem_Icc (h.le.trans (Nat.le_succ n))
  have hc := h.copyH_lt_nearH_lt_farH hI
  have hcont : Continuous fun e => nearH n R θ (θ R + e) - (copyH (θ R + e) + e) := by fun_prop
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hd), mem_nhdsWithin_of_mem_nhds
    ((hcont.tendsto 0).eventually_const_lt (u := 0) (by simpa using hc.1))] with e he hce
  rw [squarePiece, if_neg (by omega : R ≠ 0)]
  simp only [between, mem_ofPred_eq, add_sub_cancel_left, mem_Ioo]
  exact ⟨⟨by linarith [he.1], by linarith [he.2]⟩, by linarith [he.1], by linarith⟩

/-- When the finger passes no crossing the square at the tip is left of the extra point. -/
theorem eventually_squarePiece_root : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    (1 - e, e) ∈ squarePiece n R θ 0 := by
  obtain ⟨hw, -, h2, -⟩ := h.margins
  filter_upwards [Ioo_mem_nhdsGT
    (lt_min (lt_min h.zero_lt_min_nearH (show (0 : ℝ) < width n R θ from hw))
      (show (0 : ℝ) < 1 / 4 by norm_num))] with e he
  simp only [lt_min_iff, mem_Ioo] at he
  obtain ⟨he0, ⟨⟨hN, hh⟩, hew⟩, hq⟩ := he
  rw [squarePiece, if_pos rfl]
  refine ⟨⟨he0, lt_min hN hh⟩, ?_, ?_⟩ <;> simp only [Prod.fst_swap, Prod.snd_swap]
  · rw [nearT, turned_of_le hq.le]
    linarith [mul_nonneg h.lean_pos.le he0.le]
  · exact lt_min (by linarith [h.apply_one_pos]) (by linarith [turned_nonneg e])

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
