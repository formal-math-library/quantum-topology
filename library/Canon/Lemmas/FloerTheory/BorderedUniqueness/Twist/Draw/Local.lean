/-
The new curves near the crossings of a fingered twisted collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Frame

/-!
# Near the crossings

In a small box about a crossing the new lower curves are one graph, of the loop, of the copy or of
a side of the finger.  Points on either side of the graph are in the window after at most one
translation, with known position against the other graphs.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsGap.copy_sides`: near a copy.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsGap.near_sides`: near the near side.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsGap.far_sides`: near the far side.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable {n R : ℕ} {θ : ℕ → ℝ}

namespace IsGap

variable {η : ℝ} (hη : IsGap n R θ η) (h : IsKnots n R θ)
include hη h

theorem mem_Ioo_one {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (θ k - η) (θ k + η)) : t ∈ Ioo (0 : ℝ) 1 ∧ t < θ n + η := by
  have h1 := hη.two_mul_le 0 (Nat.zero_le n)
  rw [h.zero] at h1
  have h2 := hη.two_mul_le n le_rfl
  rw [h.succ_last] at h2
  have h3 : θ 1 ≤ θ k := h.apply_le hk (hk'.trans (Nat.le_succ n))
  have h4 := h.apply_le hk' (Nat.le_succ n)
  exact ⟨⟨by linarith [ht.1, hη.pos], by linarith [ht.2, hη.pos]⟩, by linarith [ht.2]⟩

theorem lt_tip {k : ℕ} (hk : k ≤ R) {t : ℝ} (ht : t ∈ Ioo (θ k - η) (θ k + η)) :
    t + width n R θ < tip n R θ := by
  obtain ⟨hw, -, -, h3, -⟩ := h.margins
  linarith [h.apply_le hk (h.le.trans (Nat.le_succ n)), hη.le_width, ht.2]

/-- Below the loop near it there is nothing, and on it only the loop. -/
theorem loop_near {k : ℕ} (hk : k ≤ n) {t v : ℝ} (ht : t ∈ Ioo (θ k - η) (θ k + η))
    (hv : v ∈ Ioo (-η) η) :
    ((t, v) ∈ lowerCurves n R θ ↔ v = 0 ∨ k = 0 ∧ t = 0) ∧
      (v = bump n R θ (t - turned v) ↔ v = 0) ∧
      ((∃ i : ℤ, t + i = turned v) ↔ k = 0 ∧ t = 0) := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
  have hv' : turned v = 0 := turned_of_le (by linarith [hv.2, hη.le_height])
  have h0 := h.mem_Icc (hk.trans (Nat.le_succ n))
  have hkn := h.apply_le hk (Nat.le_succ n)
  have hfirst := hη.two_mul_le 0 (Nat.zero_le n)
  rw [h.zero] at hfirst
  have hbump : v = bump n R θ (t - turned v) ↔ v = 0 := by
    rw [hv', sub_zero]
    have hout : bump n R θ t = 0 := by
      rcases lt_or_ge t 0 with q | q
      · rw [← bump_add_int t 1]
        refine h.bump_of_le ⟨by push_cast; linarith [ht.1, hη.le_height, h0.1],
          by push_cast; linarith⟩ ?_
        push_cast
        linarith [le_abs_self (t + 1 - root n θ), ht.1, hη.le_width, h0.1]
      · refine h.bump_of_le ⟨q, by linarith [ht.2, hη.le_width]⟩ ?_
        linarith [neg_le_abs (t - root n θ), ht.2, hη.le_width]
    rw [hout]
  have hcopy : (∃ i : ℤ, t + i = turned v) ↔ k = 0 ∧ t = 0 := by
    rw [hv']
    constructor
    · rintro ⟨i, hi⟩
      rcases Nat.eq_zero_or_pos k with q | q
      · subst q
        have a1 : (-1 : ℝ) < i := by linarith [ht.2, hη.le_height, h.zero]
        have a2 : (i : ℝ) < 1 := by linarith [ht.1, hη.le_height, h.zero]
        norm_cast at a1 a2
        obtain rfl : i = 0 := by omega
        exact ⟨rfl, by simpa using hi⟩
      · obtain ⟨⟨a, b⟩, -⟩ := hη.mem_Ioo_one h q hk ht
        have a1 : (-1 : ℝ) < i := by linarith
        have a2 : (i : ℝ) < 0 := by linarith
        norm_cast at a1 a2
        omega
    · rintro ⟨-, q⟩
      exact ⟨0, by simpa using q⟩
  exact ⟨by rw [h.mem_lowerCurves_iff_bump, hbump, hcopy], hbump, hcopy⟩

/-- Near a copy. -/
theorem copy_sides {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ n) {t v : ℝ}
    (ht : t ∈ Ioo (θ k - η) (θ k + η)) (hv : v ∈ Ioo (-η) η) :
    ((t, copyH t + v) ∈ lowerCurves n R θ ↔ v = 0) ∧
      (v < 0 → (t, copyH t + v) ∈ window) ∧
      (0 < v → (t + 1, copyH t + v) ∈ window ∧ copyH t + v < nearH n R θ t) := by
  obtain ⟨⟨t0, t1⟩, tn⟩ := hη.mem_Ioo_one h hk hk' ht
  obtain ⟨hw, h1, h2, -⟩ := h.margins
  set Y := copyH t + v with hY
  have hY0 : 0 < Y := by
    rw [hY, copyH]
    linarith [hv.1, hη.le_height]
  have hgap : copyH t + η < nearH n R θ t := by
    rw [copyH, nearH, lt_div_iff₀ (by linarith [h.lean_lt_one])]
    nlinarith [hη.le_width, h.lean_pos, hη.pos]
  have hY2 : Y ≤ 1 / 2 ∨ top n R θ < Y := by
    by_cases q : Y ≤ top n R θ
    exacts [.inl (q.trans h.top_mem.2.le), .inr (not_le.1 q)]
  have hbelow : v < 0 → (t, Y) ∈ window := fun q => by
    refine ⟨hY0, ?_, show t < 1 + turned Y by linarith [turned_nonneg Y]⟩
    show turned Y < t
    by_contra! hc
    rcases hc.lt_or_eq with e | e
    · linarith [(lt_turned_iff ⟨t0.le, t1⟩).1 e]
    · linarith [(turned_eq_iff ⟨t0, t1⟩).1 e.symm]
  have habove : 0 < v → (t + 1, Y) ∈ window ∧ Y < nearH n R θ t := fun q => by
    refine ⟨⟨hY0, show turned Y < t + 1 by linarith [turned_le_one Y], ?_⟩, by linarith [hv.2]⟩
    show t + 1 < 1 + turned Y
    linarith [(lt_turned_iff ⟨t0.le, t1⟩).2 (show copyH t < Y by linarith)]
  refine ⟨⟨fun hm => ?_, fun q => ?_⟩, hbelow, habove⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with q | q
    · refine h.notMem_raisedFinger (.inr (.inl ?_)) ((h.mem_lowerCurves_window (hbelow q)).1 hm)
      linarith [(h.lt_farT hY0.le).2, hη.le_width, h.lean_pos,
        show root n θ - 2 * width n R θ ≤ farT n R θ Y by
          unfold farT; linarith [turned_nonneg Y, mul_nonneg h.lean_pos.le hY0.le]]
    · obtain ⟨hwin, hnear⟩ := habove q
      have hm' : (t + 1, Y) ∈ lowerCurves n R θ := by
        obtain ⟨i, hi⟩ := hm
        exact ⟨i - 1, by simpa [add_assoc] using hi⟩
      refine h.notMem_raisedFinger ?_ ((h.mem_lowerCurves_window hwin).1 hm')
      rcases hY2 with e | e
      · exact .inr (.inr (h.nearT_lt_of_lt_nearH ⟨t0.le, t1.le⟩ hY0.le e hnear))
      · exact .inl e
  · exact ⟨0, .inr (.inl (by
      show t + (0 : ℤ) = turned Y
      rw [hY, q, add_zero, Int.cast_zero, add_zero]
      exact ((turned_eq_iff ⟨t0, t1⟩).2 rfl).symm))⟩

/-- Near the two sides of the finger at a crossing that it passes. -/
theorem finger_gaps {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R) {t : ℝ}
    (ht : t ∈ Ioo (θ k - η) (θ k + η)) :
    t ∈ Ioo (0 : ℝ) 1 ∧ copyH t + η < nearH n R θ t ∧ nearH n R θ t + η < farH n R θ t ∧
      farH n R θ t ≤ top n R θ := by
  obtain ⟨htI, -⟩ := hη.mem_Ioo_one h hk (hk'.trans h.le) ht
  have htip := hη.lt_tip h hk' ht
  obtain ⟨hw, h1, h2, -⟩ := h.margins
  have hl := h.lean_pos
  have hl1 := h.lean_lt_one
  refine ⟨htI, ?_, ?_, ?_⟩
  · rw [copyH, nearH, lt_div_iff₀ (by linarith)]
    nlinarith [hη.le_width, htI.1]
  · rw [nearH, farH, div_add' _ _ _ (by linarith : (4 - lean n R θ) ≠ 0),
      div_lt_div_iff₀ (by linarith) (by linarith)]
    have ha : lean n R θ * (t + 2 - root n θ) ≤ 4 * width n R θ := by
      rw [← h.lean_mul_top]
      have : t + 2 - root n θ ≤ 4 * top n R θ := by
        unfold top
        linarith
      nlinarith
    nlinarith [hη.le_width, mul_le_mul_of_nonneg_left hl1.le hl.le,
      mul_nonneg hη.pos.le (mul_self_nonneg (lean n R θ))]
  · rw [← h.farH_tip]
    exact h.monotone_farH (by linarith)

/-- Near the near side. -/
theorem near_sides {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R) {t v : ℝ}
    (ht : t ∈ Ioo (θ k - η) (θ k + η)) (hv : v ∈ Ioo (-η) η) :
    ((t, nearH n R θ t + v) ∈ lowerCurves n R θ ↔ v = 0) ∧
      (t + 1, nearH n R θ t + v) ∈ window ∧ copyH t < nearH n R θ t + v ∧
      nearH n R θ t + v < min (farH n R θ t) (top n R θ) := by
  obtain ⟨⟨t0, t1⟩, g1, g2, g3⟩ := hη.finger_gaps h hk hk' ht
  set Y := nearH n R θ t + v with hY
  have hc : copyH t < Y := by linarith [hv.1]
  have hF : Y < farH n R θ t := by linarith [hv.2]
  have hY2 : Y ≤ 1 / 2 := by linarith [h.top_mem.2]
  have hY0 : 0 < Y := (copyH_pos t0.le).trans hc
  have hwin : (t + 1, Y) ∈ window := ⟨hY0, show turned Y < t + 1 by linarith [turned_le_one Y],
    show t + 1 < 1 + turned Y by linarith [(lt_turned_iff ⟨t0.le, t1⟩).2 hc]⟩
  refine ⟨⟨fun hm => ?_, fun q => ?_⟩, hwin, hc, lt_min hF (hF.trans_le g3)⟩
  · by_contra hne
    have hm' : (t + 1, Y) ∈ lowerCurves n R θ := by
      obtain ⟨i, hi⟩ := hm
      exact ⟨i - 1, by simpa [add_assoc] using hi⟩
    rcases lt_or_gt_of_ne hne with q | q
    · exact h.notMem_raisedFinger (.inr (.inr (h.nearT_lt_of_lt_nearH ⟨t0.le, t1.le⟩ hY0.le hY2
        (by linarith)))) ((h.mem_lowerCurves_window hwin).1 hm')
    · exact IsKnots.notMem_raisedFinger_inside (hF.trans_le g3)
        (h.farT_lt_of_lt_farH ⟨t0.le, t1.le⟩ hY2 hF)
        (h.lt_nearT_of_nearH_lt ⟨t0.le, t1.le⟩ hY2 (by linarith))
        ((h.mem_lowerCurves_window hwin).1 hm')
  · refine mem_lowerCurves_of_mem_raisedFinger (i := 1) ?_
    rw [Int.cast_one]
    refine .inl ⟨hY0.le, (hF.trans_le g3).le, .inr ?_⟩
    show t + 1 = nearT n R θ Y
    have hq : 1 / 4 ≤ Y := by
      rw [copyH] at hc
      linarith
    rw [nearT, turned_of_mem ⟨hq, hY2⟩, hY, q, add_zero]
    have he : nearH n R θ t * (4 - lean n R θ) = t + 2 - root n θ - 2 * width n R θ :=
      div_mul_cancel₀ _ (by linarith [h.lean_lt_one])
    linarith

/-- Near the far side. -/
theorem far_sides {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R) {t v : ℝ}
    (ht : t ∈ Ioo (θ k - η) (θ k + η)) (hv : v ∈ Ioo (-η) η) :
    ((t, farH n R θ t + v) ∈ lowerCurves n R θ ↔ v = 0) ∧
      (t + 1, farH n R θ t + v) ∈ window ∧ nearH n R θ t < farH n R θ t + v ∧
      farH n R θ t + v < 1 := by
  obtain ⟨⟨t0, t1⟩, g1, g2, g3⟩ := hη.finger_gaps h hk hk' ht
  set Y := farH n R θ t + v with hY
  have hN : nearH n R θ t < Y := by linarith [hv.1]
  have hc : copyH t < Y := by linarith [hη.pos]
  have hY0 : 0 < Y := (copyH_pos t0.le).trans hc
  have hY1 : Y < 1 := by linarith [hv.2, hη.le_height, h.top_mem.2]
  have hwin : (t + 1, Y) ∈ window := ⟨hY0, show turned Y < t + 1 by linarith [turned_le_one Y],
    show t + 1 < 1 + turned Y by linarith [(lt_turned_iff ⟨t0.le, t1⟩).2 hc]⟩
  have hfar2 : farH n R θ t ≤ 1 / 2 := g3.trans h.top_mem.2.le
  refine ⟨⟨fun hm => ?_, fun q => ?_⟩, hwin, hN, hY1⟩
  · by_contra hne
    have hm' : (t + 1, Y) ∈ lowerCurves n R θ := by
      obtain ⟨i, hi⟩ := hm
      exact ⟨i - 1, by simpa [add_assoc] using hi⟩
    rcases lt_or_gt_of_ne hne with q | q
    · have hYT : Y < top n R θ := by linarith
      exact IsKnots.notMem_raisedFinger_inside hYT
        (h.farT_lt_of_lt_farH ⟨t0.le, t1.le⟩ (by linarith) (by linarith))
        (h.lt_nearT_of_nearH_lt ⟨t0.le, t1.le⟩ (by linarith) hN)
        ((h.mem_lowerCurves_window hwin).1 hm')
    · exact h.notMem_raisedFinger (.inr (.inl (h.lt_farT_of_farH_lt ⟨t0.le, t1.le⟩ hfar2
        (by linarith)))) ((h.mem_lowerCurves_window hwin).1 hm')
  · refine mem_lowerCurves_of_mem_raisedFinger (i := 1) ?_
    rw [Int.cast_one, hY, q, add_zero]
    refine .inl ⟨by show 0 ≤ farH n R θ t; linarith, g3, .inl ?_⟩
    exact (h.farT_farH ⟨t0.le, t1.le⟩ hfar2).symm

end IsGap

end FloerTheory.BorderedUniqueness.FingerDrawing

end
