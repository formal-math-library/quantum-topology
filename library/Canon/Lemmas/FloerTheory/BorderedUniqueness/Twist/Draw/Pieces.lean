/-
The small faces of a fingered twisted collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Cells
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Between

/-!
# The pieces of the window

The window off the curves is covered by the translates of the images of the cells, by open discs
that are faces of the new diagram, and by a few open sets that will be in the face of the base
point: the inside of the foot of the finger and what is left beside the images at the tip.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.pieces`: the discs.
* `FloerTheory.BorderedUniqueness.FingerDrawing.baseParts`: the rest.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.window_cases`: the cover.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.pairwise_disjoint_pieces`: no overlaps.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- The points off the new curves and the fibres. -/
def free (n R : ℕ) (θ : ℕ → ℝ) : Set (ℝ × ℝ) :=
  {p | p ∉ lowerCurves n R θ ∧ p ∉ fibres n θ}

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The cell between the loop and the copy. -/
def lowerPiece (k : ℕ) : Set (ℝ × ℝ) :=
  between (θ k) (θ (k + 1)) (fun _ => 0) copyH

/-- The cell between the copy and the near side. -/
def squarePiece (k : ℕ) : Set (ℝ × ℝ) :=
  if k = 0 then Prod.swap ⁻¹' between 0 (min (nearH n R θ (θ 1)) (1 / 2)) (nearT n R θ)
    fun Y => min (1 + θ 1) (1 + turned Y)
  else between (1 + θ k) (1 + θ (k + 1)) (fun t => copyH (t - 1)) fun t => nearH n R θ (t - 1)

/-- The cell between the two sides of the finger. -/
def stripPiece (k : ℕ) : Set (ℝ × ℝ) :=
  between (1 + θ k) (1 + min (θ (k + 1)) (tip n R θ + width n R θ))
    (fun t => nearH n R θ (t - 1)) fun t => min (farH n R θ (t - 1)) (top n R θ)

/-- The discs. -/
def pieces : Set (Set (ℝ × ℝ)) :=
  lowerPiece θ '' Iio n ∪ squarePiece n R θ '' Iio R ∪ stripPiece n R θ '' Icc 1 R

/-- The inside of the foot of the finger. -/
def footPart : Set (ℝ × ℝ) :=
  Prod.swap ⁻¹' between (-(1 / 2)) (min (farH n R θ (θ 1)) (top n R θ)) (farT n R θ)
    fun Y => min (nearT n R θ Y) (1 + θ 1)

/-- What is beside the finger when it passes no crossing. -/
def tonguePart : Set (ℝ × ℝ) :=
  Prod.swap ⁻¹' between 0 1 (fun Y => max (θ n) (turned Y))
    fun Y => min (farT n R θ Y) (1 + θ 1)

/-- What is above the finger when it passes no crossing. -/
def roofPart : Set (ℝ × ℝ) :=
  Prod.swap ⁻¹' between (top n R θ) 1 (fun Y => max (θ n) (turned Y))
    fun Y => min (1 + θ 1) (1 + turned Y)

/-- What is beyond the far side when it passes all crossings. -/
def beyondPart : Set (ℝ × ℝ) :=
  between (1 + θ n) (1 + tip n R θ) (fun t => farH n R θ (t - 1)) fun _ => 1

/-- The parts of the face of the base point. -/
def baseParts : Set (Set (ℝ × ℝ)) :=
  {S | S = footPart n R θ ∨ S = squarePiece n R θ R ∨
    R = 0 ∧ (S = tonguePart n R θ ∨ S = roofPart n R θ) ∨
      1 ≤ R ∧ R = n ∧ S = beyondPart n R θ}

variable {n R : ℕ} {θ : ℕ → ℝ}

theorem isOpen_preimage_swap {S : Set (ℝ × ℝ)} (hS : IsOpen S) :
    IsOpen (Prod.swap ⁻¹' S) :=
  hS.preimage continuous_swap

theorem isPreconnected_preimage_swap {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) :
    IsPreconnected (Prod.swap ⁻¹' S) := by
  rw [← image_swap_eq_preimage_swap]
  exact hS.image _ continuous_swap.continuousOn

theorem copyH_pos {t : ℝ} (ht : 0 ≤ t) : 0 < copyH t := by
  unfold copyH
  linarith

theorem copyH_lt_one {t : ℝ} (ht : t ≤ 1) : copyH t < 1 := by
  unfold copyH
  linarith

namespace IsKnots

variable (h : IsKnots n R θ)
include h

theorem nearH_lt_top {t : ℝ} (ht : t < tip n R θ + width n R θ) :
    nearH n R θ t < top n R θ := by
  rw [← h.nearH_tip]
  exact div_lt_div_of_pos_right (by linarith) (by linarith [h.lean_lt_one])

theorem top_le_farH {t : ℝ} (ht : tip n R θ - width n R θ ≤ t) :
    top n R θ ≤ farH n R θ t := h.farH_tip.symm.le.trans (h.monotone_farH ht)

theorem theta_one_mem : θ 1 ∈ Icc (0 : ℝ) 1 := h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n))

theorem translate_mem_Icc {k : ℕ} (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ Ioo (1 + θ k) (1 + θ (k + 1))) : t - 1 ∈ Icc (0 : ℝ) 1 :=
  h.Ioo_subset_Icc hk ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- A point strictly between two successive crossings, or between the last and the first of the
next period, is on no fibre. -/
theorem notMem_fibres {t y : ℝ} (j : ℤ)
    (ht : (∃ k ≤ n, t + j ∈ Ioo (θ k) (θ (k + 1))) ∨ t + j ∈ Ioo (θ n) (1 + θ 1)) :
    (t, y) ∉ fibres n θ := by
  rintro ⟨i, l, hl, hl', e⟩
  simp only at e
  obtain ⟨hl0, hl1⟩ : 0 < θ l ∧ θ l < 1 :=
    ⟨h.zero ▸ h.apply_lt hl (hl'.trans (Nat.le_succ n)),
      (h.apply_le hl' (Nat.le_succ n)).trans_lt h.apply_last_lt_one⟩
  rcases ht with ⟨k, hk, a, b⟩ | ⟨a, b⟩
  · obtain ⟨k0, -⟩ := h.mem_Icc (hk.trans (Nat.le_succ n))
    obtain ⟨-, k1⟩ := h.mem_Icc (Nat.succ_le_succ hk)
    have h1 : (-1 : ℝ) < ((j - i : ℤ) : ℝ) := by push_cast; linarith
    have h2 : ((j - i : ℤ) : ℝ) < 1 := by push_cast; linarith
    norm_cast at h1 h2
    obtain rfl : j = i := by omega
    rw [e] at a b
    rcases lt_or_ge k l with q | q
    · linarith [h.apply_le q (hl'.trans (Nat.le_succ n))]
    · linarith [h.apply_le q (hk.trans (Nat.le_succ n))]
  · have q1 := h.apply_le hl (hl'.trans (Nat.le_succ n))
    have q2 := h.apply_le hl' (Nat.le_succ n)
    have h1 : (0 : ℝ) < ((j - i : ℤ) : ℝ) := by push_cast; linarith
    have h2 : ((j - i : ℤ) : ℝ) < 1 := by push_cast; linarith
    norm_cast at h1 h2
    omega

/-- A point of the window clear of the finger, in an interval of fibres, is free. -/
theorem mem_free {t Y : ℝ} (hw : (t, Y) ∈ window)
    (hf : (t, Y) ∉ raisedFinger n R θ)
    (ht : ∃ j : ℤ,
      (∃ k ≤ n, t + j ∈ Ioo (θ k) (θ (k + 1))) ∨ t + j ∈ Ioo (θ n) (1 + θ 1)) :
    (t, Y) ∈ free n R θ :=
  ⟨fun hc => hf ((h.mem_lowerCurves_window hw).1 hc), ht.elim fun j hj => h.notMem_fibres j hj⟩

/-- The translate of the image of a cell is free. -/
theorem cellImage_free {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ} (hp : p ∈ cellImage n R θ k) :
    (p.1 + 1, p.2) ∈ free n R θ := by
  refine h.mem_free (h.cellImage_window hk hp)
    (h.notMem_raisedFinger (h.cellImage_apart hk hp)) ?_
  have hi := h.cellImage_interval hk hp
  split_ifs at hi with e
  · exact ⟨0, .inr (by simpa using hi)⟩
  · exact ⟨-1, .inl ⟨k, hk, by simp; linarith [hi.1], by simp; linarith [hi.2]⟩⟩

/-! ### The sets -/

theorem nearT_mem {Y : ℝ} (hY : Y ∈ Icc (-(1 / 2) : ℝ) 1) :
    θ n + turned Y < farT n R θ Y ∧ θ n + turned Y < nearT n R θ Y ∧
      farT n R θ Y < 1 + turned Y ∧ nearT n R θ Y < 1 + turned Y := by
  obtain ⟨hw, h1, h2, -⟩ := h.margins
  have := mul_le_mul_of_nonneg_left hY.1 h.lean_pos.le
  have := mul_le_mul_of_nonneg_left hY.2 h.lean_pos.le
  have := h.lean_le
  unfold farT nearT
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem lowerPiece_spec {k : ℕ} (hk : k < n) {p : ℝ × ℝ} (hp : p ∈ lowerPiece θ k) :
    p ∈ window ∧ p.2 < 1 ∧ p ∈ free n R θ := by
  obtain ⟨t, Y⟩ := p
  obtain ⟨ht, h0, hY⟩ := hp
  simp only at ht h0 hY
  have ht' := h.Ioo_subset_Icc hk.le ht
  have htn : t < θ n := ht.2.trans_le (h.apply_le hk (Nat.le_succ n))
  have hρ : turned Y < t := by
    by_contra! hc
    rcases hc.lt_or_eq with e | e
    · exact hY.not_gt ((lt_turned_iff ⟨ht'.1, htn.trans h.apply_last_lt_one⟩).1 e)
    · have h0t : 0 < t := (h.mem_Icc (hk.le.trans (Nat.le_succ n))).1.trans_lt ht.1
      exact hY.ne ((turned_eq_iff ⟨h0t, htn.trans h.apply_last_lt_one⟩).1 e.symm)
  have hw : (t, Y) ∈ window :=
    ⟨h0, hρ, show t < 1 + turned Y by
      linarith [turned_nonneg Y, htn.trans h.apply_last_lt_one]⟩
  refine ⟨hw, hY.trans (copyH_lt_one ht'.2), h.mem_free hw
    (h.notMem_raisedFinger (.inr (.inl ?_))) ⟨0, .inl ⟨k, hk.le, by simpa using ht⟩⟩⟩
  exact htn.trans (h.lt_farT h0.le).2

theorem squarePiece_spec {k : ℕ} (hk : k ≤ R) {p : ℝ × ℝ} (hp : p ∈ squarePiece n R θ k) :
    p ∈ window ∧ p.2 < 1 ∧ p ∈ free n R θ := by
  obtain ⟨t, Y⟩ := p
  unfold squarePiece at hp
  split_ifs at hp with e
  · obtain ⟨hY, hl, hr⟩ := hp
    simp only [Prod.swap_prod_mk, lt_min_iff, mem_Ioo] at hY hl hr
    obtain ⟨m1, m2, -, -⟩ := h.nearT_mem (Y := Y) ⟨by linarith, by linarith⟩
    have hn := h.margins.2.2.2.2.2.2.1
    have hw : (t, Y) ∈ window := ⟨hY.1, show turned Y < t by linarith, hr.2⟩
    exact ⟨hw, by linarith, h.mem_free hw (h.notMem_raisedFinger (.inr (.inr hl)))
      ⟨0, .inr ⟨by simp; linarith [turned_nonneg Y], by simpa using hr.1⟩⟩⟩
  · obtain ⟨ht, hl, hr⟩ := hp
    simp only at ht hl hr
    have hkn : k ≤ n := hk.trans h.le
    have ht' := h.translate_mem_Icc hkn ht
    have htn : t - 1 < 1 := by
      linarith [ht.2, (h.mem_Icc (Nat.succ_le_succ hkn)).2]
    have hY0 : 0 < Y := (copyH_pos ht'.1).trans hl
    have hρ : t < 1 + turned Y := by
      linarith [(lt_turned_iff ⟨ht'.1, htn⟩).2 hl]
    have hw : (t, Y) ∈ window := ⟨hY0, show turned Y < t by
      linarith [turned_le_one Y, ht.1, (h.mem_Icc (hkn.trans (Nat.le_succ n))).1], hρ⟩
    have hY1 : Y < 1 := hr.trans
      ((h.copyH_lt_nearH_lt_farH ht').2.trans (h.farH_mem ht').2)
    refine ⟨hw, hY1, h.mem_free hw (h.notMem_raisedFinger ?_) ⟨-1, .inl ⟨k, hkn, ?_⟩⟩⟩
    · by_cases hT : Y ≤ top n R θ
      · refine .inr (.inr ?_)
        linarith [h.nearT_lt_of_lt_nearH ht' hY0.le (hT.trans h.top_mem.2.le) hr]
      · exact .inl (not_le.1 hT)
    · simp only [Int.cast_neg, Int.cast_one, mem_Ioo]
      constructor <;> linarith [ht.1, ht.2]

theorem stripPiece_spec {k : ℕ} (hk : k ≤ R) {p : ℝ × ℝ} (hp : p ∈ stripPiece n R θ k) :
    p ∈ window ∧ p.2 < 1 ∧ p ∈ free n R θ ∧ p.2 < top n R θ ∧
      farT n R θ p.2 < p.1 ∧ p.1 < nearT n R θ p.2 := by
  obtain ⟨t, Y⟩ := p
  obtain ⟨ht, hl, hr⟩ := hp
  simp only [lt_min_iff, mem_Ioo] at ht hl hr ⊢
  have htk : t ∈ Ioo (1 + θ k) (1 + θ (k + 1)) :=
    ⟨ht.1, ht.2.trans_le (add_le_add le_rfl (min_le_left _ _))⟩
  have hkn : k ≤ n := hk.trans h.le
  have ht' := h.translate_mem_Icc hkn htk
  have hc := h.copyH_lt_nearH_lt_farH ht'
  have hY2 : Y ≤ 1 / 2 := hr.2.le.trans h.top_mem.2.le
  have hY0 : 0 < Y := (copyH_pos ht'.1).trans (hc.1.trans hl)
  have hF : farT n R θ Y < t := by linarith [h.farT_lt_of_lt_farH ht' hY2 hr.1]
  have hN : t < nearT n R θ Y := by linarith [h.lt_nearT_of_nearH_lt ht' hY2 hl]
  obtain ⟨-, -, -, m4⟩ := h.nearT_mem (Y := Y) ⟨by linarith, by linarith⟩
  have hw : (t, Y) ∈ window := ⟨hY0, show turned Y < t by
    linarith [(h.lt_farT hY0.le).1], show t < 1 + turned Y by linarith⟩
  refine ⟨hw, by linarith, h.mem_free hw (notMem_raisedFinger_inside hr.2 hF hN)
    ⟨-1, .inl ⟨k, hkn, ?_⟩⟩, hr.2, hF, hN⟩
  simp only [Int.cast_neg, Int.cast_one, mem_Ioo]
  constructor <;> linarith [htk.1, htk.2]

/-- The discs lie in the window below the height one and are free. -/
theorem pieces_spec {S : Set (ℝ × ℝ)} (hS : S ∈ pieces n R θ) {p : ℝ × ℝ} (hp : p ∈ S) :
    p ∈ window ∧ p.2 < 1 ∧ p ∈ free n R θ := by
  rcases hS with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · exact h.lowerPiece_spec hk hp
  · exact h.squarePiece_spec (le_of_lt hk) hp
  · obtain ⟨a, b, c, -⟩ := h.stripPiece_spec hk.2 hp
    exact ⟨a, b, c⟩

theorem footPart_spec {p : ℝ × ℝ} (hp : p ∈ footPart n R θ) :
    p.2 ∈ Ioo (-(1 / 2) : ℝ) 1 ∧ p.2 < top n R θ ∧ farT n R θ p.2 < p.1 ∧
      p.1 < nearT n R θ p.2 ∧ p.1 ∈ Ioo (θ n) (1 + θ 1) := by
  obtain ⟨t, Y⟩ := p
  obtain ⟨hY, hl, hr⟩ := hp
  simp only [Prod.swap_prod_mk, lt_min_iff, mem_Ioo] at hY hl hr ⊢
  have h1 : Y < 1 := hY.2.2.trans (by linarith [h.top_mem.2])
  obtain ⟨m1, -, -, -⟩ := h.nearT_mem (Y := Y) ⟨hY.1.le, h1.le⟩
  exact ⟨⟨hY.1, h1⟩, hY.2.2, hl, hr.1, by linarith [turned_nonneg Y], hr.2⟩

/-- The parts of the face of the base point are free. -/
theorem baseParts_spec {S : Set (ℝ × ℝ)} (hS : S ∈ baseParts n R θ) {p : ℝ × ℝ} (hp : p ∈ S) :
    (0 < p.2 → p ∈ window) ∧ p.2 ∈ Ioo (-(1 / 2) : ℝ) 1 ∧ p ∈ free n R θ := by
  have hn := h.margins.2.2.2.2.2.2.1
  rcases hS with rfl | rfl | ⟨hR, rfl | rfl⟩ | ⟨hR, e, rfl⟩
  · obtain ⟨hY, hT, hF, hN, ht⟩ := h.footPart_spec hp
    obtain ⟨t, Y⟩ := p
    simp only at hY hT hF hN ht ⊢
    obtain ⟨m1, -, -, m4⟩ := h.nearT_mem (Y := Y) ⟨hY.1.le, hY.2.le⟩
    have hwin : 0 < Y → (t, Y) ∈ window :=
      fun h0 => ⟨h0, show turned Y < t by linarith, show t < 1 + turned Y by linarith⟩
    refine ⟨hwin, hY, ?_⟩
    by_cases h0 : 0 < Y
    · exact h.mem_free (hwin h0) (notMem_raisedFinger_inside hT hF hN)
        ⟨0, .inr (by simpa using ht)⟩
    rw [not_lt] at h0
    refine ⟨?_, h.notMem_fibres 0 (.inr (by simpa using ht))⟩
    have hρ : turned Y = 0 := turned_of_le (by linarith)
    obtain ⟨hw, h1, h2, h3, h4, h5, -, h7, -⟩ := h.margins
    have hleanY := mul_le_mul_of_nonneg_left hY.1.le h.lean_pos.le
    rintro ⟨i, ⟨hY0, a, b⟩ | e | e⟩
    · simp only at hY0 a b
      rw [farT, hY0, mul_zero, turned_of_le (by norm_num)] at hF
      rw [nearT, hY0, mul_zero, turned_of_le (by norm_num)] at hN
      have : (0 : ℝ) < i := by linarith
      have : (i : ℝ) < 1 := by linarith
      norm_cast at *
      omega
    · simp only [hρ] at e
      have : (-1 : ℝ) < i := by linarith [m4]
      have : (i : ℝ) < 0 := by linarith [m1]
      norm_cast at *
      omega
    · obtain ⟨⟨hl, hr⟩, h0', -⟩ := h.mem_Icc_of_mem_raisedFinger e
      simp only at hl hr h0'
      obtain rfl : Y = 0 := le_antisymm h0 h0'
      rw [farT, mul_zero, hρ] at hF
      rw [nearT, mul_zero, hρ] at hN
      have : (-1 : ℝ) < i := by linarith
      have : (i : ℝ) < 1 := by linarith
      norm_cast at *
      obtain rfl : i = 0 := by omega
      rw [Int.cast_zero, add_zero] at e
      rcases e with ⟨-, -, q | q⟩ | ⟨q, -, -⟩ <;> simp only [farT, nearT, mul_zero, hρ] at q
      · linarith
      · linarith
      · linarith [h.top_mem.1]
  · obtain ⟨a, b, c⟩ := h.squarePiece_spec le_rfl hp
    exact ⟨fun _ => a, ⟨by linarith [a.1], b⟩, c⟩
  · obtain ⟨t, Y⟩ := p
    obtain ⟨hY, hl, hr⟩ := hp
    simp only [Prod.swap_prod_mk, lt_min_iff, max_lt_iff, mem_Ioo] at hY hl hr ⊢
    obtain ⟨-, -, m3, -⟩ := h.nearT_mem (Y := Y) ⟨by linarith, hY.2.le⟩
    have hw : (t, Y) ∈ window := ⟨hY.1, hl.2, show t < 1 + turned Y by linarith⟩
    exact ⟨fun _ => hw, ⟨by linarith, hY.2⟩, h.mem_free hw
      (h.notMem_raisedFinger (.inr (.inl hr.1))) ⟨0, .inr (by simpa using ⟨hl.1, hr.2⟩)⟩⟩
  · obtain ⟨t, Y⟩ := p
    obtain ⟨hY, hl, hr⟩ := hp
    simp only [Prod.swap_prod_mk, lt_min_iff, max_lt_iff, mem_Ioo] at hY hl hr ⊢
    have hY0 : 0 < Y := by linarith [h.top_mem.1]
    have hw : (t, Y) ∈ window := ⟨hY0, hl.2, hr.2⟩
    exact ⟨fun _ => hw, ⟨by linarith, hY.2⟩, h.mem_free hw
      (h.notMem_raisedFinger (.inl hY.1)) ⟨0, .inr (by simpa using ⟨hl.1, hr.1⟩)⟩⟩
  · obtain ⟨t, Y⟩ := p
    obtain ⟨ht, hl, hY⟩ := hp
    simp only at ht hl hY ⊢
    obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
    have ht' : t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hc := h.copyH_lt_nearH_lt_farH ht'
    have hlt : t - 1 < 1 := by linarith [ht.2]
    have hY0 : 0 < Y := (copyH_pos ht'.1).trans ((hc.1.trans hc.2).trans hl)
    have hρ := (lt_turned_iff ⟨ht'.1, hlt⟩).2 ((hc.1.trans hc.2).trans hl)
    have hwin : (t, Y) ∈ window := ⟨hY0, show turned Y < t by linarith [turned_le_one Y, ht.1],
      show t < 1 + turned Y by linarith⟩
    refine ⟨fun _ => hwin, ⟨by linarith, hY⟩, h.mem_free hwin (h.notMem_raisedFinger ?_)
      ⟨-1, .inl ⟨n, le_rfl, ?_⟩⟩⟩
    · by_cases hT : Y ≤ top n R θ
      · refine .inr (.inl ?_)
        linarith [h.lt_farT_of_farH_lt ht' ((hl.le.trans hT).trans h.top_mem.2.le) hl]
      · exact .inl (not_le.1 hT)
    · simp only [Int.cast_neg, Int.cast_one, mem_Ioo, h.succ_last]
      constructor <;> linarith [ht.1, ht.2]

/-! ### The cover -/

theorem exists_interval {t : ℝ} (h0 : 0 < t) (hn : t < θ n)
    (hne : ∀ k, 1 ≤ k → k ≤ n → t ≠ θ k) : ∃ k < n, t ∈ Ioo (θ k) (θ (k + 1)) := by
  classical
  have hex : ∃ k, t < θ k := ⟨n, hn⟩
  have hle : Nat.find hex ≤ n := Nat.find_le hn
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun e => ?_)
    have := Nat.find_spec hex
    rw [e, h.zero] at this
    linarith
  refine ⟨k, by omega, lt_of_le_of_ne ?_ ?_, hk ▸ Nat.find_spec hex⟩
  · exact not_lt.1 (Nat.find_min hex (by omega))
  · rcases Nat.eq_zero_or_pos k with rfl | q
    · rw [h.zero]
      exact h0.ne
    · exact (hne k q (by omega)).symm

/-- A point of an interval with the edge below it is in the image of the cell. -/
theorem mem_cellImage_of {k : ℕ} (hk : 1 ≤ k) (hk' : k < n) {p : ℝ × ℝ}
    (hY : p.2 ∈ Ioo (0 : ℝ) 1) (ht : p.1 ∈ Ioo (θ k) (θ (k + 1)))
    (hf : crest n R θ p.1 < p.2) : p ∈ cellImage n R θ k := by
  have hne : k ≠ 0 := by omega
  have e : sourceT n R θ k p = p.1 := by
    simp only [sourceT, srcL, srcR, dstL, dstR, if_neg hne, if_neg hk'.ne]
    exact affine_self (ht.1.trans ht.2) _
  refine ⟨hY, by simpa [dstL, dstR, hne, hk'.ne] using ht, ?_⟩
  rwa [e, h.foot_eq_crest (hk.trans hk'.le)
    ((h.apply_le hk (hk'.le.trans (Nat.le_succ n))).trans ht.1.le)]

/-- A point left of the copy above the bound of the edge is in the image of the last cell. -/
theorem mem_cellImage_last {p : ℝ × ℝ} (hn : 1 ≤ n)
    (hY : p.2 ∈ Ioo (0 : ℝ) 1) (ht : θ n < p.1) (hρ : p.1 < turned p.2)
    (hb : R = n → top n R θ < p.2) : p ∈ cellImage n R θ n := by
  have hne : n ≠ 0 := by omega
  have hlast : copyH (θ n) < p.2 :=
    (lt_turned_iff ⟨h.margins.2.2.2.2.2.2.1, h.apply_last_lt_one⟩).1 (ht.trans hρ)
  have hmem : p.1 ∈ Ioo (dstL n θ n p.2) (dstR n R θ n p.2) := by
    simp only [dstL, dstR, if_neg hne, if_pos, mem_Ioo]
    exact ⟨ht, lt_max_of_lt_right hρ⟩
  have hs := h.sourceT_mem le_rfl hmem
  refine ⟨hY, hmem, ?_⟩
  rw [h.foot_eq_crest hn ((h.apply_le hn (Nat.le_succ n)).trans hs.1.le)]
  rcases h.le.lt_or_eq with e | e
  · rwa [h.crest_of_ge ((h.apply_le e (Nat.le_succ n)).trans hs.1.le)
      (h.margins.2.2.2.2.2.2.1.trans hs.1.le), min_eq_right hs.1.le]
  · refine (max_lt ?_ ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (hb e))))
    rwa [min_eq_right hs.1.le]

/-- A point between the copy and the far side is in the image of the first cell. -/
theorem mem_cellImage_zero {p : ℝ × ℝ} (hR : 1 ≤ R) (hY : p.2 ∈ Ioo (0 : ℝ) 1)
    (hl : max (θ n) (turned p.2) < p.1 + 1) (hr : p.1 + 1 < farT n R θ p.2)
    (hr' : p.1 < θ 1) : p ∈ cellImage n R θ 0 := by
  have hmem : p.1 ∈ Ioo (dstL n θ 0 p.2) (dstR n R θ 0 p.2) := by
    simp only [dstL, dstR, if_pos, leftT, rightT, if_neg (show R ≠ 0 by omega), mem_Ioo,
      lt_min_iff]
    exact ⟨by linarith, by linarith, hr'⟩
  have hn : 1 ≤ n := le_trans hR h.le
  have hu := affine_mem (hmem.1.trans hmem.2) (h.src_lt (Nat.zero_le n) p.2) hmem
  refine ⟨hY, hmem, ?_⟩
  set u := sourceT n R θ 0 p
  replace hu : u ∈ Ioo (startT n R θ p.2) (stopT n R θ p.2) := by
    simpa [u, sourceT, srcL, srcR] using hu
  have h1 := h.apply_one_pos
  have hb : 0 < farH n R θ (θ 1) := by linarith [(h.farH_mem h.theta_one_mem).1]
  rw [startT, stopT, if_neg (show R ≠ 0 by omega), if_neg (show R ≠ 0 by omega)] at hu
  obtain ⟨hu1, hu2⟩ := hu
  have hul : u ≤ θ 1 := by
    linarith [mul_le_mul_of_nonneg_left (show 2 + clip (p.2 / farH n R θ (θ 1)) ≤ 3 by
      linarith [(clip_mem (p.2 / farH n R θ (θ 1))).2]) (show 0 ≤ θ 1 / 3 by linarith)]
  have ca : 1 - 3 * (u / θ 1) < clip (p.2 / lastH n θ) := by
    have : 1 - clip (p.2 / lastH n θ) < 3 * (u / θ 1) := by
      rw [mul_div, lt_div_iff₀ h1]
      linarith
    linarith
  have cb : 3 * (u / θ 1) - 2 < clip (p.2 / farH n R θ (θ 1)) := by
    have : 3 * (u / θ 1) < 2 + clip (p.2 / farH n R θ (θ 1)) := by
      rw [mul_div, div_lt_iff₀ h1]
      linarith
    linarith
  rw [foot, if_pos hul, valley, if_neg (show R ≠ 0 by omega)]
  refine max_lt ?_ (max_lt ?_ hY.1)
  · rw [← lt_div_iff₀' (h.lastH_pos hn)]
    exact ca.trans_le (clip_le (div_nonneg hY.1.le (h.lastH_pos hn).le))
  · rw [← lt_div_iff₀' hb]
    exact cb.trans_le (clip_le (div_nonneg hY.1.le hb.le))

/-- A free point of the window is in the translate of an image, in a disc or in the face of the
base point. -/
theorem window_cases {p : ℝ × ℝ} (hw : p ∈ window) (hY1 : p.2 < 1) (hf : p ∈ free n R θ) :
    (∃ k ≤ n, (p.1 - 1, p.2) ∈ cellImage n R θ k) ∨ (∃ S ∈ pieces n R θ, p ∈ S) ∨
      ∃ S ∈ baseParts n R θ, p ∈ S := by
  obtain ⟨t, Y⟩ := p
  obtain ⟨h0, hρ, hρ'⟩ := hw
  simp only at h0 hρ hρ' hY1 ⊢
  have hfin : (t, Y) ∉ raisedFinger n R θ := fun hc =>
    hf.1 (mem_lowerCurves_of_mem_raisedFinger (i := 0) (by simpa using hc))
  have hfib : ∀ (i : ℤ) k, 1 ≤ k → k ≤ n → t + i ≠ θ k :=
    fun i k a b e => hf.2 ⟨i, k, a, b, e⟩
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h.margins
  have hT := h.top_mem
  have hT1 := hT.1
  have hT2 := hT.2
  have hρ0 := turned_nonneg Y
  have hρ1 := turned_le_one Y
  rcases lt_trichotomy t (θ n) with htn | htn | htn
  · obtain ⟨k, hk, hkt⟩ := h.exists_interval (t := t) (by linarith) htn
      fun k a b => by simpa using hfib 0 k a b
    refine .inr (.inl ⟨_, .inl (.inl ⟨k, hk, rfl⟩), hkt, h0, ?_⟩)
    show Y < copyH t
    by_contra! hc
    have ht1 : t < 1 := htn.trans h.apply_last_lt_one
    rcases hc.lt_or_eq with e | e
    · linarith [(lt_turned_iff ⟨(by linarith : (0 : ℝ) ≤ t), ht1⟩).2 e]
    · linarith [(turned_eq_iff ⟨(by linarith : (0 : ℝ) < t), ht1⟩).2 e.symm]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · linarith [h.zero]
    · exact absurd (show t + ((0 : ℤ) : ℝ) = θ n by simpa using htn) (hfib 0 n hn le_rfl)
  rcases lt_trichotomy t (1 + θ 1) with hA | hA | hA
  · have hfoot : ∀ Y, Y < farH n R θ (θ 1) → Y < top n R θ → farT n R θ Y < t →
        t < nearT n R θ Y → -(1 / 2) < Y → (t, Y) ∈ footPart n R θ :=
      fun Y a b c d e => ⟨⟨e, lt_min a b⟩, c, lt_min d hA⟩
    have hsq : ∀ Y, 0 < Y → Y < nearH n R θ (θ 1) → Y < 1 / 2 → nearT n R θ Y < t →
        t < 1 + turned Y → (t, Y) ∈ squarePiece n R θ 0 := fun Y a b c d e => by
      rw [squarePiece, if_pos rfl]
      exact ⟨⟨a, lt_min b c⟩, d, lt_min hA e⟩
    rcases Nat.eq_zero_or_pos R with hR | hR
    · have hq : tip n R θ + 8 * width n R θ ≤ θ 1 := by simpa [hR] using h4
      rcases lt_trichotomy (top n R θ) Y with e | e | e
      · exact .inr (.inr ⟨_, .inr (.inr (.inl ⟨hR, .inr rfl⟩)),
          ⟨e, hY1⟩, max_lt htn hρ, lt_min hA hρ'⟩)
      · rcases lt_trichotomy t (farT n R θ Y) with q | q | q
        · exact .inr (.inr ⟨_, .inr (.inr (.inl ⟨hR, .inl rfl⟩)),
            ⟨h0, hY1⟩, max_lt htn hρ, lt_min q hA⟩)
        · exact absurd (.inl ⟨h0.le, e.ge, .inl q⟩) hfin
        · rcases lt_or_ge (nearT n R θ Y) t with q' | q'
          · refine .inr (.inr ⟨_, .inr (.inl rfl), hR ▸ hsq Y h0 ?_ (by linarith) q' hρ'⟩)
            rw [← e]
            exact h.top_lt_nearH (by linarith)
          · exact absurd (.inr ⟨e.symm, q.le, q'⟩) hfin
      · rcases lt_trichotomy t (farT n R θ Y) with q | q | q
        · exact .inr (.inr ⟨_, .inr (.inr (.inl ⟨hR, .inl rfl⟩)),
            ⟨h0, hY1⟩, max_lt htn hρ, lt_min q hA⟩)
        · exact absurd (.inl ⟨h0.le, e.le, .inl q⟩) hfin
        · rcases lt_trichotomy t (nearT n R θ Y) with q' | q' | q'
          · exact .inr (.inr ⟨_, .inl rfl, hfoot Y
              (e.trans_le (h.top_le_farH (by linarith))) e q q' (by linarith)⟩)
          · exact absurd (.inl ⟨h0.le, e.le, .inr q'⟩) hfin
          · refine .inr (.inr ⟨_, .inr (.inl rfl), hR ▸ hsq Y h0 ?_ (by linarith) q' hρ'⟩)
            exact e.trans (h.top_lt_nearH (by linarith))
    · have hb := h.farH_le_top hR
      have hc := h.copyH_lt_nearH_lt_farH h.theta_one_mem
      by_cases q : t < farT n R θ Y
      · exact .inl ⟨0, Nat.zero_le n, h.mem_cellImage_zero hR ⟨h0, hY1⟩
          (by simpa using max_lt htn hρ) (by simpa using q) (by simp; linarith)⟩
      rw [not_lt] at q
      have hYb : Y < farH n R θ (θ 1) := by
        by_contra! hcY
        linarith [h.farT_farH h.theta_one_mem (hb.trans hT.2.le), h.strictMono_farT.monotone hcY]
      have hYT : Y < top n R θ := hYb.trans_le hb
      rcases q.lt_or_eq with q | q
      · rcases lt_trichotomy t (nearT n R θ Y) with q' | q' | q'
        · exact .inr (.inr ⟨_, .inl rfl, hfoot Y hYb hYT q q' (by linarith)⟩)
        · exact absurd (.inl ⟨h0.le, hYT.le, .inr q'⟩) hfin
        · refine .inr (.inl ⟨_, .inl (.inr ⟨0, hR, rfl⟩), hsq Y h0 ?_ (by linarith) q' hρ'⟩)
          by_contra! hcN
          rcases hcN.lt_or_eq with e | e
          · linarith [h.lt_nearT_of_nearH_lt h.theta_one_mem (hYT.le.trans hT.2.le) e]
          · have := h.nearT_lt_of_lt_nearH (t := θ 1) (y := Y)
            have hq : 1 / 4 < Y := by
              have := hc.1
              rw [copyH] at this
              linarith [h.theta_one_mem.1]
            rw [nearT, turned_of_mem ⟨hq.le, hYT.le.trans hT.2.le⟩] at q'
            have he : nearH n R θ (θ 1) * (4 - lean n R θ) =
                θ 1 + 2 - root n θ - 2 * width n R θ :=
              div_mul_cancel₀ _ (by linarith [h.lean_lt_one])
            rw [e] at he
            linarith
      · exact absurd (.inl ⟨h0.le, hYT.le, .inl q.symm⟩) hfin
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · linarith [h.succ_last]
    · exact absurd (show t + ((-1 : ℤ) : ℝ) = θ 1 by simp; linarith) (hfib (-1) 1 le_rfl hn)
  -- above, beyond the first crossing of the next period
  set u := t - 1 with hu
  have hθ1 := h.apply_one_pos
  have hu0 : 0 < u := by linarith
  have hu1 : u < 1 := by linarith
  have hn : 1 ≤ n := by
    by_contra! hc
    obtain rfl : n = 0 := by omega
    linarith [h.succ_last]
  have hcY : copyH u < Y := (lt_turned_iff ⟨hu0.le, hu1⟩).1 (by linarith)
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu1.le⟩
  obtain ⟨k, hk, hk1, hkt⟩ : ∃ k, k ≤ n ∧ 1 ≤ k ∧ u ∈ Ioo (θ k) (θ (k + 1)) := by
    rcases lt_trichotomy u (θ n) with e | e | e
    · obtain ⟨k, hk, hkt⟩ := h.exists_interval hu0 e fun k a b hc => hfib (-1) k a b (by
        simp; linarith)
      refine ⟨k, hk.le, Nat.pos_of_ne_zero fun hc => ?_, hkt⟩
      subst hc
      linarith [hkt.2]
    · exact absurd (show t + ((-1 : ℤ) : ℝ) = θ n by simp; linarith) (hfib (-1) n hn le_rfl)
    · exact ⟨n, le_rfl, hn, e, h.succ_last ▸ hu1⟩
  have hk0 : k ≠ 0 := by omega
  have hsquare : Y < nearH n R θ u → (t, Y) ∈ squarePiece n R θ k := fun e => by
    rw [squarePiece, if_neg hk0]
    exact ⟨⟨by linarith [hkt.1], by linarith [hkt.2]⟩, hcY, e⟩
  -- the image, when the edge is below
  have himage : R < k ∨ (min (farH n R θ u) (top n R θ) < Y ∨ tip n R θ + width n R θ < u) ∧
      ¬ Y < nearH n R θ u ∧ (k = n → R = n → top n R θ < Y) →
        ∃ k ≤ n, (u, Y) ∈ cellImage n R θ k := fun hyp => by
    rcases hk.lt_or_eq with e | rfl
    · refine ⟨k, hk, h.mem_cellImage_of hk1 e ⟨h0, hY1⟩ hkt ?_⟩
      show crest n R θ u < Y
      rw [crest, min_eq_left (hkt.2.le.trans (h.apply_le e (Nat.le_succ n)))]
      refine max_lt hcY ?_
      rcases hyp with q | ⟨q | q, hN, -⟩
      · refine ((min_le_right _ _).trans ((min_le_right _ _).trans ?_)).trans_lt h0
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (div_nonpos_of_nonpos_of_nonneg
          (by linarith [hkt.1, h.apply_le q (hk.trans (Nat.le_succ n))]) (by linarith [h.mark_lt]))
      · exact lt_of_le_of_lt (min_le_min_left _ (min_le_left _ _)) q
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
          ((h.top_lt_nearH q).trans_le (not_lt.1 hN))
    · refine ⟨k, hk, h.mem_cellImage_last hn ⟨h0, hY1⟩ hkt.1 (by linarith) fun e => ?_⟩
      rcases hyp with q | ⟨-, -, q⟩
      exacts [absurd q (by omega), q rfl e]
  by_cases hRk : R < k
  · exact .inl (himage (.inl hRk))
  rw [not_lt] at hRk
  rcases lt_trichotomy Y (nearH n R θ u) with e | e | e
  · rcases hRk.lt_or_eq with q | rfl
    exacts [.inr (.inl ⟨_, .inl (.inr ⟨k, q, rfl⟩), hsquare e⟩),
      .inr (.inr ⟨_, .inr (.inl rfl), hsquare e⟩)]
  · by_cases q : Y ≤ top n R θ
    · refine absurd (.inl ⟨h0.le, q, .inr ?_⟩) hfin
      show t = nearT n R θ Y
      have he : nearH n R θ u * (4 - lean n R θ) = u + 2 - root n θ - 2 * width n R θ :=
        div_mul_cancel₀ _ (by linarith [h.lean_lt_one])
      have hq : 1 / 4 ≤ Y := by
        rw [copyH] at hcY
        linarith
      rw [nearT, turned_of_mem ⟨hq, q.trans hT.2.le⟩]
      rw [← e] at he
      linarith
    · exact .inl (himage (.inr ⟨.inl ((min_le_right _ _).trans_lt (not_le.1 q)), e.not_lt,
        fun _ _ => not_le.1 q⟩))
  by_cases hYT : top n R θ < Y
  · exact .inl (himage (.inr ⟨.inl ((min_le_right _ _).trans_lt hYT), e.not_gt, fun _ _ => hYT⟩))
  rw [not_lt] at hYT
  have hY2 : Y ≤ 1 / 2 := hYT.trans hT.2.le
  have huN : u < tip n R θ + width n R θ := by
    by_contra! hc
    linarith [h.monotone_nearH hc, h.nearH_tip]
  rcases lt_trichotomy Y (farH n R θ u) with q | q | q
  · have hF : farT n R θ Y < t := by linarith [h.farT_lt_of_lt_farH huI hY2 q]
    have hN : t ≤ nearT n R θ Y := by linarith [h.lt_nearT_of_nearH_lt huI hY2 e]
    rcases hYT.lt_or_eq with hYT | hYT
    · refine .inr (.inl ⟨_, .inr ⟨k, ⟨hk1, hRk⟩, rfl⟩, ⟨by linarith [hkt.1], ?_⟩, e,
        lt_min q hYT⟩)
      show t < 1 + min (θ (k + 1)) (tip n R θ + width n R θ)
      linarith [lt_min hkt.2 huN]
    · exact absurd (.inr ⟨hYT, hF.le, hN⟩) hfin
  · refine absurd (.inl ⟨h0.le, hYT, .inl ?_⟩) hfin
    show t = farT n R θ Y
    have he := h.farT_farH huI (q ▸ hY2)
    rw [← q] at he
    linarith
  · by_cases hlast : k = n ∧ R = n
    · obtain ⟨rfl, rfl⟩ := hlast
      refine .inr (.inr ⟨_, .inr (.inr (.inr ⟨hk1, rfl, rfl⟩)),
        ⟨by linarith [hkt.1], ?_⟩, q, hY1⟩)
      show t < 1 + tip R R θ
      by_contra! hc
      linarith [h.top_le_farH (t := u) (by linarith)]
    · exact .inl (himage (.inr ⟨.inl ((min_le_left _ _).trans_lt q), e.not_gt,
        fun a b => absurd ⟨a, b⟩ hlast⟩))

/-! ### No overlaps -/

theorem squarePiece_interval {k : ℕ} {p : ℝ × ℝ} (hp : p ∈ squarePiece n R θ k) :
    p.1 ∈ if k = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ k) (1 + θ (k + 1)) := by
  obtain ⟨t, Y⟩ := p
  unfold squarePiece at hp
  split_ifs at hp ⊢ with e
  · obtain ⟨hY, hl, hr⟩ := hp
    simp only [Prod.swap_prod_mk, lt_min_iff, mem_Ioo] at hY hl hr ⊢
    obtain ⟨-, m, -, -⟩ := h.nearT_mem (Y := Y) ⟨by linarith, by linarith⟩
    exact ⟨by linarith [turned_nonneg Y], hr.1⟩
  · exact hp.1

theorem interval_unique {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) {t : ℝ}
    (a : t ∈ Ioo (θ j) (θ (j + 1))) (b : t ∈ Ioo (θ k) (θ (k + 1))) : j = k := by
  rcases lt_trichotomy j k with e | e | e
  · linarith [a.2, b.1, h.apply_le e (hk.trans (Nat.le_succ n))]
  · exact e
  · linarith [b.2, a.1, h.apply_le e (hj.trans (Nat.le_succ n))]

theorem upper_unique {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) {t : ℝ}
    (a : t ∈ if j = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ j) (1 + θ (j + 1)))
    (b : t ∈ if k = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ k) (1 + θ (k + 1))) : j = k := by
  split_ifs at a b with e e' e'
  · omega
  · linarith [a.2, b.1, h.apply_le (Nat.pos_of_ne_zero e') (hk.trans (Nat.le_succ n))]
  · linarith [b.2, a.1, h.apply_le (Nat.pos_of_ne_zero e) (hj.trans (Nat.le_succ n))]
  · exact h.interval_unique hj hk (t := t - 1) ⟨by linarith [a.1], by linarith [a.2]⟩
      ⟨by linarith [b.1], by linarith [b.2]⟩

theorem lower_upper {j k : ℕ} (hj : j < n) (hk : k ≤ n) {t : ℝ}
    (a : t ∈ Ioo (θ j) (θ (j + 1)))
    (b : t ∈ if k = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ k) (1 + θ (k + 1))) : False := by
  have := h.apply_le hj (Nat.le_succ n)
  split_ifs at b with e
  · linarith [a.2, b.1]
  · linarith [a.2, b.1, (h.mem_Icc (hk.trans (Nat.le_succ n))).1, h.apply_last_lt_one]

omit h in
theorem stripPiece_interval {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ stripPiece n R θ k) :
    p.1 ∈ if k = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ k) (1 + θ (k + 1)) := by
  rw [if_neg (by omega)]
  exact ⟨hp.1.1, hp.1.2.trans_le (add_le_add le_rfl (min_le_left _ _))⟩

omit h in
theorem square_strip {k : ℕ} (hk : 1 ≤ k) {p : ℝ × ℝ} (a : p ∈ squarePiece n R θ k)
    (b : p ∈ stripPiece n R θ k) : False := by
  rw [squarePiece, if_neg (by omega)] at a
  linarith [a.2.2, b.2.1]

/-- The discs are disjoint. -/
theorem pairwise_disjoint_pieces : (pieces n R θ).Pairwise Disjoint := by
  intro S hS T hT hne
  rw [Set.disjoint_left]
  intro p a b
  rcases hS with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;>
    rcases hT with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
  · exact hne (congrArg _ (h.interval_unique (le_of_lt hj) (le_of_lt hk) a.1 b.1))
  · exact h.lower_upper hj ((le_of_lt hk).trans h.le) a.1 (h.squarePiece_interval b)
  · exact h.lower_upper hj (hk.2.trans h.le) a.1 (stripPiece_interval hk.1 b)
  · exact h.lower_upper hk ((le_of_lt hj).trans h.le) b.1 (h.squarePiece_interval a)
  · exact hne (congrArg _ (h.upper_unique ((le_of_lt hj).trans h.le) ((le_of_lt hk).trans h.le)
      (h.squarePiece_interval a) (h.squarePiece_interval b)))
  · obtain rfl := h.upper_unique ((le_of_lt hj).trans h.le) (hk.2.trans h.le)
      (h.squarePiece_interval a) (stripPiece_interval hk.1 b)
    exact square_strip hk.1 a b
  · exact h.lower_upper hk (hj.2.trans h.le) b.1 (stripPiece_interval hj.1 a)
  · obtain rfl := h.upper_unique (hj.2.trans h.le) ((le_of_lt hk).trans h.le)
      (stripPiece_interval hj.1 a) (h.squarePiece_interval b)
    exact square_strip hj.1 b a
  · exact hne (congrArg _ (h.upper_unique (hj.2.trans h.le) (hk.2.trans h.le)
      (stripPiece_interval hj.1 a) (stripPiece_interval hk.1 b)))

/-- The discs miss the parts of the face of the base point. -/
theorem disjoint_pieces_baseParts {S T : Set (ℝ × ℝ)} (hS : S ∈ pieces n R θ)
    (hT : T ∈ baseParts n R θ) : Disjoint S T := by
  rw [Set.disjoint_left]
  intro p a b
  have h0 : 0 < p.2 := (h.pieces_spec hS a).1.1
  have hTi : ∃ k, k ≤ n ∧ p.1 ∈
      (if k = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ k) (1 + θ (k + 1))) ∧
      (k = 0 ∧ p ∈ footPart n R θ ∨
        k = R ∧ (p ∈ squarePiece n R θ R ∨ R = 0 ∨
          1 ≤ R ∧ farH n R θ (p.1 - 1) < p.2)) := by
    rcases hT with rfl | rfl | ⟨hR, rfl | rfl⟩ | ⟨hR, e, rfl⟩
    · exact ⟨0, Nat.zero_le n, by simpa using (h.footPart_spec b).2.2.2.2, .inl ⟨rfl, b⟩⟩
    · exact ⟨R, h.le, h.squarePiece_interval b, .inr ⟨rfl, .inl b⟩⟩
    · obtain ⟨-, hl, hr⟩ := b
      simp only [Prod.fst_swap, Prod.snd_swap, max_lt_iff, lt_min_iff] at hl hr
      exact ⟨0, Nat.zero_le n, by simpa using ⟨hl.1, hr.2⟩, .inr ⟨hR.symm, .inr (.inl hR)⟩⟩
    · obtain ⟨-, hl, hr⟩ := b
      simp only [Prod.fst_swap, Prod.snd_swap, max_lt_iff, lt_min_iff] at hl hr
      exact ⟨0, Nat.zero_le n, by simpa using ⟨hl.1, hr.1⟩, .inr ⟨hR.symm, .inr (.inl hR)⟩⟩
    · refine ⟨n, le_rfl, ?_, .inr ⟨e.symm, .inr (.inr ⟨hR, b.2.1⟩)⟩⟩
      rw [if_neg (by omega), h.succ_last]
      exact ⟨b.1.1, b.1.2.trans_le (by
        linarith [h.margins.2.2.2.2.2.1, h.margins.2.2.1, h.margins.1])⟩
  obtain ⟨k, hk, hki, hkc⟩ := hTi
  rcases hS with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact h.lower_upper hj hk a.1 hki
  · obtain rfl := h.upper_unique ((le_of_lt hj).trans h.le) hk (h.squarePiece_interval a) hki
    have hjR : j < R := hj
    rcases hkc with ⟨rfl, hb⟩ | ⟨e, -⟩
    · obtain ⟨-, -, -, hN, -⟩ := h.footPart_spec hb
      rw [squarePiece, if_pos rfl] at a
      exact lt_irrefl _ (a.2.1.trans hN)
    · omega
  · obtain rfl := h.upper_unique (hj.2.trans h.le) hk (stripPiece_interval hj.1 a) hki
    rcases hkc with ⟨e, -⟩ | ⟨rfl, hb | e | ⟨-, hb⟩⟩
    · exact absurd hj.1 (by omega)
    · exact square_strip hj.1 hb a
    · exact absurd hj.1 (by omega)
    · exact hb.not_gt (lt_of_lt_of_le a.2.2 (min_le_left _ _))

/-- The image of a cell misses the discs. -/
theorem disjoint_cellImage_pieces {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ}
    (hp : p ∈ cellImage n R θ k) {S : Set (ℝ × ℝ)} (hS : S ∈ pieces n R θ)
    (hq : (p.1 + 1, p.2) ∈ S) : False := by
  have hi := h.cellImage_interval hk hp
  rcases hS with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact h.lower_upper hj hk hq.1 hi
  · obtain rfl := h.upper_unique ((le_of_lt hj).trans h.le) hk (h.squarePiece_interval hq) hi
    have hjR : j < R := hj
    have hjn : j < n := hjR.trans_le h.le
    obtain ⟨t, Y⟩ := p
    rcases Nat.eq_zero_or_pos j with e | e
    · subst e
      rw [squarePiece, if_pos rfl] at hq
      obtain ⟨hY, hl, -⟩ := hq
      obtain ⟨-, ⟨-, hr⟩, -⟩ := hp
      simp only [dstR, if_pos, rightT, if_neg (show R ≠ 0 by omega), lt_min_iff,
        Prod.swap_prod_mk, mem_Ioo] at hr hY hl
      have hYT : Y ≤ top n R θ := hY.2.1.le.trans
        ((h.copyH_lt_nearH_lt_farH h.theta_one_mem).2.le.trans (h.farH_le_top hjR))
      linarith [h.farT_lt_nearT hYT]
    · have hne : j ≠ 0 := by omega
      rw [squarePiece, if_neg hne] at hq
      obtain ⟨-, -, hq2⟩ := hq
      obtain ⟨-, ⟨hl, hr⟩, hf⟩ := hp
      simp only [add_sub_cancel_right, dstL, dstR, if_neg hne, if_neg hjn.ne] at hl hr hq2
      simp only [sourceT, srcL, srcR, dstL, dstR, if_neg hne, if_neg hjn.ne,
        affine_self (hl.trans hr)] at hf
      have h0 := (h.mem_Icc (hjn.le.trans (Nat.le_succ n))).1
      rw [h.foot_eq_crest (by omega) ((h.apply_le e (hjn.le.trans (Nat.le_succ n))).trans hl.le),
        h.crest_of_le ⟨h0.trans hl.le,
          hr.le.trans (h.apply_le hjR (h.le.trans (Nat.le_succ n)))⟩] at hf
      linarith [(h.copyH_lt_nearH_lt_farH (t := t) (h.Ioo_subset_Icc hjn.le ⟨hl, hr⟩)).2]
  · obtain ⟨-, -, -, hT, hF, hN⟩ := h.stripPiece_spec hj.2 hq
    rcases h.cellImage_apart hk hp with e | e | e <;> simp only at hT hF hN <;> linarith

/-- Only the image of the cell at the tip meets the face of the base point. -/
theorem eq_of_cellImage_baseParts {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ}
    (hp : p ∈ cellImage n R θ k) {S : Set (ℝ × ℝ)} (hS : S ∈ baseParts n R θ)
    (hq : (p.1 + 1, p.2) ∈ S) : k = R := by
  have hi := h.cellImage_interval hk hp
  rcases hS with rfl | rfl | ⟨hR, rfl | rfl⟩ | ⟨hR, e, rfl⟩
  · obtain ⟨-, hT, hF, hN, -⟩ := h.footPart_spec hq
    rcases h.cellImage_apart hk hp with e | e | e <;> simp only at hT hF hN <;> linarith
  · exact h.upper_unique hk h.le hi (h.squarePiece_interval hq)
  · obtain ⟨-, hl, hr⟩ := hq
    simp only [Prod.swap_prod_mk, max_lt_iff, lt_min_iff] at hl hr
    exact (h.upper_unique hk (Nat.zero_le n) hi (by simpa using ⟨hl.1, hr.2⟩)).trans hR.symm
  · obtain ⟨-, hl, hr⟩ := hq
    simp only [Prod.swap_prod_mk, max_lt_iff, lt_min_iff] at hl hr
    exact (h.upper_unique hk (Nat.zero_le n) hi (by simpa using ⟨hl.1, hr.1⟩)).trans hR.symm
  · refine (h.upper_unique hk le_rfl hi ?_).trans e.symm
    rw [if_neg (by omega), h.succ_last]
    exact ⟨hq.1.1, hq.1.2.trans_le (by
      linarith [h.margins.2.2.2.2.2.1, h.margins.2.2.1, h.margins.1])⟩

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
