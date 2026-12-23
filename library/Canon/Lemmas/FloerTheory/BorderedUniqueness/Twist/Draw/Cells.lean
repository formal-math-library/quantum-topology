/-
The images of the stretched cells of a fingered twisted collar.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Stretch

/-!
# The images of the cells

On the cell between two crossings the stretch is a bijection with an open set, whose translate by
one lies in the window and off the finger.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.cellImage`: the images.
* `FloerTheory.BorderedUniqueness.FingerDrawing.unstretch`: the inverse.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.isOpen_cellImage`: the images are open.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.cellImage_apart`: they miss the finger.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The start of the moved part of a cell. -/
def srcL (k : ℕ) (Y : ℝ) : ℝ := if k = 0 then startT n R θ Y else θ k

/-- The end of the moved part of a cell. -/
def srcR (k : ℕ) (Y : ℝ) : ℝ := if k = 0 then stopT n R θ Y else θ (k + 1)

/-- The left side of the image of a cell. -/
def dstL (k : ℕ) (Y : ℝ) : ℝ := if k = 0 then leftT n θ Y else θ k

/-- The right side of the image of a cell. -/
def dstR (k : ℕ) (Y : ℝ) : ℝ :=
  if k = 0 then rightT n R θ Y else if k = n then max (θ n) (turned Y) else θ (k + 1)

/-- The fibre from which a point of the image of a cell comes. -/
def sourceT (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  affine (dstL n θ k p.2) (dstR n R θ k p.2) (srcL n R θ k p.2) (srcR n R θ k p.2) p.1

/-- The inverse of the stretch on the image of a cell. -/
def unstretch (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (sourceT n R θ k p, sink n R θ (sourceT n R θ k p) p.2)

/-- The image of a cell. -/
def cellImage (k : ℕ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ∈ Ioo (dstL n θ k p.2) (dstR n R θ k p.2) ∧
    foot n R θ (sourceT n R θ k p) < p.2}

variable {n R : ℕ} {θ : ℕ → ℝ}

namespace IsKnots

variable (h : IsKnots n R θ)
include h

theorem Ioo_subset_Icc {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Ioo (θ k) (θ (k + 1))) :
    t ∈ Icc (0 : ℝ) 1 :=
  ⟨(h.mem_Icc (hk.trans (Nat.le_succ n))).1.trans ht.1.le,
    ht.2.le.trans (h.mem_Icc (Nat.succ_le_succ hk)).2⟩

theorem src_lt {k : ℕ} (hk : k ≤ n) (Y : ℝ) : srcL n R θ k Y < srcR n R θ k Y := by
  unfold srcL srcR
  split_ifs
  exacts [h.start_lt_stop Y, h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ hk)]

theorem src_subset {k : ℕ} (Y : ℝ) :
    Ioo (srcL n R θ k Y) (srcR n R θ k Y) ⊆ Ioo (θ k) (θ (k + 1)) := by
  unfold srcL srcR
  split_ifs with e
  · subst e
    exact Ioo_subset_Ioo (h.zero.le.trans (h.start_nonneg Y)) (h.stop_le Y)
  · exact subset_rfl

theorem dst_lt {k : ℕ} (hk : k ≤ n) {t Y : ℝ} (ht : t ∈ Ioo (θ k) (θ (k + 1))) (hY0 : 0 < Y)
    (hY : foot n R θ t < Y) : dstL n θ k Y < dstR n R θ k Y := by
  unfold dstL dstR
  split_ifs with e e'
  · exact h.left_lt_right hY0
  · subst e'
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero e
    refine lt_max_of_lt_right (h.lt_turned_of_lastH hk1 ?_)
    rw [h.foot_eq_crest hk1 ((h.apply_le hk1 (Nat.le_succ k)).trans ht.1.le)] at hY
    refine lt_of_le_of_lt ?_ hY
    rw [lastH, if_neg e]
    exact (copyH_le_copyH (le_min ht.1.le le_rfl)).trans (le_max_left _ _)
  · exact h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ hk)

/-- The stretch on a cell. -/
theorem stretch_cell {k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : t ∈ Ioo (θ k) (θ (k + 1))) (y : ℝ) :
    stretch n R θ (t, y) = (affine (srcL n R θ k (raise n R θ t y))
      (srcR n R θ k (raise n R θ t y)) (dstL n θ k (raise n R θ t y))
      (dstR n R θ k (raise n R θ t y)) t, raise n R θ t y) := by
  refine Prod.ext ?_ rfl
  show shift n R θ t _ = _
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [shift, if_pos ht.2.le]
    rfl
  have hne : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk1
  have h1 : ¬ t ≤ θ 1 := (lt_of_le_of_lt (h.apply_le hk1 (hk.trans (Nat.le_succ n))) ht.1).not_ge
  rw [shift, if_neg h1]
  rcases hk.lt_or_eq with e | rfl
  · rw [if_pos (ht.2.le.trans (h.apply_le e (Nat.le_succ n))), srcL, srcR, dstL, dstR,
      if_neg hne, if_neg hne, if_neg hne, if_neg hne, if_neg e.ne,
      affine_self (ht.1.trans ht.2)]
  · rw [if_neg ht.1.not_ge, srcL, srcR, dstL, dstR, if_neg hne, if_neg hne, if_neg hne,
      if_neg hne, if_pos rfl, h.succ_last]

theorem mem_src {k : ℕ} {t Y : ℝ} (ht : t ∈ Ioo (θ k) (θ (k + 1)))
    (hY : foot n R θ t < Y) : t ∈ Ioo (srcL n R θ k Y) (srcR n R θ k Y) := by
  unfold srcL srcR
  split_ifs with e
  · subst e
    exact h.start_lt_of_foot_lt ⟨h.zero ▸ ht.1, ht.2⟩ hY
  · exact ht

/-- The stretch maps the cell into its image, inverted there. -/
theorem stretch_mem {k : ℕ} (hk : k ≤ n) {t y : ℝ} (ht : t ∈ Ioo (θ k) (θ (k + 1)))
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    stretch n R θ (t, y) ∈ cellImage n R θ k ∧
      unstretch n R θ k (stretch n R θ (t, y)) = (t, y) := by
  have ht' := h.Ioo_subset_Icc hk ht
  have hY := h.foot_lt_raise ht'.1 hy.1
  have hY0 := lt_of_le_of_lt (h.foot_mem ht'.1).1 hY
  have hd := h.dst_lt hk ht hY0 hY
  have hs := h.src_lt hk (raise n R θ t y)
  have hsrc : sourceT n R θ k (stretch n R θ (t, y)) = t := by
    rw [h.stretch_cell hk ht]
    exact affine_affine hs hd t
  refine ⟨?_, ?_⟩
  · rw [h.stretch_cell hk ht] at hsrc ⊢
    exact ⟨⟨hY0, h.raise_lt_one ht'.1 hy.2⟩, affine_mem hs hd (h.mem_src ht hY), by rwa [hsrc]⟩
  · rw [unstretch, hsrc]
    exact Prod.ext rfl (h.sink_raise ht'.1)

theorem sourceT_mem {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (dstL n θ k p.2) (dstR n R θ k p.2)) :
    sourceT n R θ k p ∈ Ioo (θ k) (θ (k + 1)) :=
  h.src_subset _ (affine_mem (hp.1.trans hp.2) (h.src_lt hk _) hp)

/-- Every point of the image comes from the cell. -/
theorem unstretch_mem {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ} (hp : p ∈ cellImage n R θ k) :
    unstretch n R θ k p ∈ Ioo (θ k) (θ (k + 1)) ×ˢ Ioo (0 : ℝ) 1 ∧
      stretch n R θ (unstretch n R θ k p) = p := by
  obtain ⟨hY, hp, hf⟩ := hp
  have ht := h.sourceT_mem hk hp
  have ht' := h.Ioo_subset_Icc hk ht
  refine ⟨⟨ht, h.sink_mem ht'.1 ⟨hf, hY.2⟩⟩, ?_⟩
  show stretch n R θ (sourceT n R θ k p, sink n R θ (sourceT n R θ k p) p.2) = p
  rw [h.stretch_cell hk ht, h.raise_sink ht'.1]
  exact Prod.ext (affine_affine (hp.1.trans hp.2) (h.src_lt hk _) p.1) rfl

omit h in
theorem continuousOn_sourceT (k : ℕ) :
    ContinuousOn (sourceT n R θ k) {p | p.1 ∈ Ioo (dstL n θ k p.2) (dstR n R θ k p.2)} := by
  have : Continuous (srcL n R θ k) := by
    unfold srcL startT clip
    split_ifs <;> fun_prop
  have : Continuous (srcR n R θ k) := by
    unfold srcR stopT clip
    split_ifs <;> fun_prop
  have : Continuous (dstL n θ k) := by
    unfold dstL leftT
    split_ifs <;> fun_prop
  have : Continuous (dstR n R θ k) := by
    unfold dstR rightT
    split_ifs <;> fun_prop
  unfold sourceT affine
  fun_prop (disch := exact fun p hp => (sub_pos.2 (hp.1.trans hp.2)).ne')

/-- The image of a cell is open. -/
theorem isOpen_cellImage {k : ℕ} (hk : k ≤ n) : IsOpen (cellImage n R θ k) := by
  set V : Set (ℝ × ℝ) :=
    {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ∈ Ioo (dstL n θ k p.2) (dstR n R θ k p.2)}
  have hV : IsOpen V := by
    have : Continuous (dstL n θ k) := by
      unfold dstL leftT
      split_ifs <;> fun_prop
    have : Continuous (dstR n R θ k) := by
      unfold dstR rightT
      split_ifs <;> fun_prop
    exact (isOpen_Ioo.preimage continuous_snd).inter
      ((isOpen_lt (by fun_prop) continuous_fst).inter (isOpen_lt continuous_fst (by fun_prop)))
  have hf : ContinuousOn (fun p => p.2 - foot n R θ (sourceT n R θ k p)) V :=
    continuous_snd.continuousOn.sub (h.continuousOn_foot.comp
      ((continuousOn_sourceT k).mono fun p hp => hp.2)
      fun p hp => h.Ioo_subset_Icc hk (h.sourceT_mem hk hp.2))
  convert hf.isOpen_inter_preimage hV isOpen_Ioi (t := Ioi 0) using 1
  ext p
  simp [cellImage, V, and_assoc]

/-- The inverse is continuous on the image. -/
theorem continuousOn_unstretch {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (unstretch n R θ k) (cellImage n R θ k) := by
  have hs := (continuousOn_sourceT k).mono fun p (hp : p ∈ cellImage n R θ k) => hp.2.1
  have hf := h.continuousOn_foot.comp hs fun p hp =>
    h.Ioo_subset_Icc hk (h.sourceT_mem hk hp.2.1)
  refine hs.prodMk ?_
  unfold sink
  exact (continuous_snd.continuousOn (s := cellImage n R θ k)).inf
    ((continuous_snd.continuousOn.sub hf).div
    (continuous_const.continuousOn.sub (continuous_const.continuousOn.mul hf)) fun p hp => by
      show (1 : ℝ) - 2 * foot n R θ (sourceT n R θ k p) ≠ 0
      linarith [(h.foot_mem (h.Ioo_subset_Icc hk (h.sourceT_mem hk hp.2.1)).1).2])

theorem top_lt_nearH {t : ℝ} (ht : tip n R θ + width n R θ < t) :
    top n R θ < nearH n R θ t := by
  rw [← h.nearH_tip]
  exact div_lt_div_of_pos_right (by linarith) (by linarith [h.lean_lt_one])

/-- Past the tip the near side is left of a point, or the point is over the top. -/
theorem apart_of_tip_lt {t Y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (htip : tip n R θ + width n R θ < t) (hY0 : 0 ≤ Y) :
    top n R θ < Y ∨ t + 1 < farT n R θ Y ∨ nearT n R θ Y < t + 1 := by
  by_cases hY : Y ≤ top n R θ
  · exact .inr (.inr (h.nearT_lt_of_lt_nearH ht hY0 (hY.trans h.top_mem.2.le)
      (hY.trans_lt (h.top_lt_nearH htip))))
  · exact .inl (not_le.1 hY)

/-- Above the smaller of the far side and the top a point is clear of the finger. -/
theorem apart_of_min_lt {t Y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hlt : min (farH n R θ t) (top n R θ) < Y) :
    top n R θ < Y ∨ t + 1 < farT n R θ Y ∨ nearT n R θ Y < t + 1 := by
  rcases min_lt_iff.1 hlt with e | e
  · by_cases hY : Y ≤ top n R θ
    · exact .inr (.inl (h.lt_farT_of_farH_lt ht ((e.le.trans hY).trans h.top_mem.2.le) e))
    · exact .inl (not_le.1 hY)
  · exact .inl e

/-- The image of a cell lies to the left of the copy and less than a period. -/
theorem cellImage_window {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ} (hp : p ∈ cellImage n R θ k) :
    (p.1 + 1, p.2) ∈ window := by
  obtain ⟨hY, ⟨hl, hr⟩, hf⟩ := hp
  refine ⟨hY.1, ?_, ?_⟩
  · show turned p.2 < p.1 + 1
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [dstL, if_pos rfl] at hl
      linarith [(h.left_mem (Y := p.2)).2]
    · rw [dstL, if_neg (by omega)] at hl
      linarith [turned_le_one p.2, (h.mem_Icc (hk.trans (Nat.le_succ n))).1]
  · show p.1 + 1 < 1 + turned p.2
    have ht := h.sourceT_mem hk (p := p) ⟨hl, hr⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [dstR, if_pos rfl, rightT] at hr
      split_ifs at hr with e
      · linarith [min_le_right (θ 1) (turned p.2)]
      · obtain ⟨hw, -, h2, -⟩ := h.margins
        have : farT n R θ p.2 < 1 + turned p.2 := by
          unfold farT
          linarith [mul_le_of_le_one_right h.lean_pos.le hY.2.le, h.lean_le]
        linarith [min_le_left (farT n R θ p.2 - 1) (θ 1)]
    rcases hk.lt_or_eq with e | rfl
    · rw [dstR, if_neg (by omega), if_neg e.ne] at hr
      rw [dstL, if_neg (by omega)] at hl
      have hlt : p.1 < 1 := hr.trans_le (h.mem_Icc (Nat.succ_le_succ hk)).2
      have hs : sourceT n R θ k p = p.1 := by
        have hne : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk1
        simp only [sourceT, srcL, srcR, dstL, dstR, if_neg hne, if_neg e.ne]
        exact affine_self (h.apply_lt (Nat.lt_succ_self k) (Nat.succ_le_succ hk)) _
      rw [hs, h.foot_eq_crest (le_trans hk1 hk) ((h.apply_le hk1 (hk.trans (Nat.le_succ n))).trans
        hl.le), crest, min_eq_left (hr.le.trans (h.apply_le e (Nat.le_succ n)))] at hf
      have h0 := (h.mem_Icc (hk.trans (Nat.le_succ n))).1
      linarith [(lt_turned_iff ⟨h0.trans hl.le, hlt⟩).2 ((le_max_left _ _).trans_lt hf)]
    · rw [dstL, if_neg (by omega)] at hl
      rw [dstR, if_neg (by omega), if_pos rfl] at hr
      rcases lt_max_iff.1 hr with e | e <;> linarith

/-- The image of a cell is off the finger. -/
theorem cellImage_apart {k : ℕ} (hk : k ≤ n) {p : ℝ × ℝ} (hp : p ∈ cellImage n R θ k) :
    top n R θ < p.2 ∨ p.1 + 1 < farT n R θ p.2 ∨ nearT n R θ p.2 < p.1 + 1 := by
  obtain ⟨t, Y⟩ := p
  obtain ⟨hY, ⟨hl, hr⟩, hf⟩ := hp
  simp only at hY hl hr hf ⊢
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := h.margins
  set u := sourceT n R θ k (t, Y) with hu
  have hsu := h.sourceT_mem hk (p := (t, Y)) ⟨hl, hr⟩
  rw [← hu] at hsu
  rw [sourceT] at hu
  have hu' := h.Ioo_subset_Icc hk hsu
  by_cases hYt : top n R θ < Y
  · exact .inl hYt
  rw [not_lt] at hYt
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [dstL, dstR, srcL, srcR, if_pos] at hl hr hu
    rcases Nat.eq_zero_or_pos R with e | e
    · have ev : valley n R θ u < Y := by
        rwa [foot, if_pos hsu.2.le] at hf
      rw [valley, if_pos e, max_lt_iff, max_lt_iff] at ev
      have hθ := h.apply_one_pos
      set a := leftT n θ Y with ha
      set b := rightT n R θ Y with hb
      simp only [startT, stopT, if_pos e] at hu
      -- the place in the image is that in the cell
      have hab : a < b := h.left_lt_right hY.1
      have hlen : b - a ≤ 2 := by
        linarith [(h.left_mem (Y := Y)).1.1, right_le (n := n) (R := R) (θ := θ) (Y := Y), ha, hb,
          (h.mem_Icc (Nat.succ_le_succ (Nat.zero_le n))).2]
      have hu2 : u / θ 1 * (b - a) = t - a := by
        have := (sub_pos.2 hab).ne'
        rw [hu, affine]
        field_simp
        ring
      have hT : 0 < top n R θ := by linarith [h.top_mem.1]
      have hmin : ¬ 1 ≤ min (u / (θ 1 * width n R θ))
          ((θ 1 - u) / (θ 1 * (width n R θ / 2))) := fun hc => by
        rw [min_eq_left hc, mul_one] at ev
        linarith [ev.2.2]
      rw [le_min_iff, not_and_or, not_le, not_le, div_lt_one (mul_pos hθ hw),
        div_lt_one (mul_pos hθ (half_pos hw))] at hmin
      rcases hmin with hm | hm
      · refine .inr (.inl ?_)
        have hs : u / θ 1 < width n R θ := by rwa [div_lt_iff₀' hθ]
        have : a + 1 + 6 * width n R θ ≤ farT n R θ Y := by
          rw [ha, leftT, farT]
          linarith [mul_nonneg h.lean_pos.le hY.1.le, max_le
            (show θ n ≤ θ n + turned Y by linarith [turned_nonneg Y])
            (show turned Y ≤ θ n + turned Y by linarith)]
        nlinarith
      · refine .inr (.inr ?_)
        have hs : 1 - u / θ 1 < width n R θ / 2 := by
          rw [one_sub_div hθ.ne']
          rwa [div_lt_iff₀' hθ]
        have : nearT n R θ Y - 1 + 5 * width n R θ ≤ b := by
          rw [hb, rightT, if_pos e, nearT]
          subst e
          have hn1 := h.nearT_top
          rw [nearT] at hn1
          refine le_min ?_ (by linarith [mul_nonneg h.lean_pos.le hY.1.le])
          rcases le_total Y (1 / 4) with hq | hq
          · rw [turned_of_le hq]
            linarith [mul_nonneg h.lean_pos.le hY.1.le]
          · rw [turned_of_mem ⟨hq, hYt.trans h.top_mem.2.le⟩]
            rw [turned_of_mem ⟨h.top_mem.1.le, h.top_mem.2.le⟩] at hn1
            nlinarith [h.lean_lt_one]
        nlinarith
    · rw [rightT, if_neg (by omega)] at hr
      exact .inr (.inl (by linarith [min_le_left (farT n R θ Y - 1) (θ 1)]))
  · have hne : k ≠ 0 := Nat.one_le_iff_ne_zero.1 hk1
    simp only [dstL, dstR, srcL, srcR, if_neg hne] at hl hr hu
    have hn : 1 ≤ n := le_trans hk1 hk
    rw [h.foot_eq_crest hn ((h.apply_le hk1 (hk.trans (Nat.le_succ n))).trans hsu.1.le)] at hf
    have htu : t ≤ u ∧ (k < n → t = u) := by
      rcases hk.lt_or_eq with e | rfl
      · rw [if_neg e.ne, affine_self (hsu.1.trans hsu.2)] at hu
        exact ⟨hu.ge, fun _ => hu.symm⟩
      · rw [if_pos rfl, h.succ_last, affine] at hu
        rw [if_pos rfl] at hr
        refine ⟨?_, fun e => absurd e (lt_irrefl _)⟩
        have hd : 0 < max (θ k) (turned Y) - θ k := by linarith
        have hd1 : max (θ k) (turned Y) - θ k ≤ 1 - θ k := by
          linarith [max_le h.apply_last_lt_one.le (turned_le_one Y)]
        have : t - θ k ≤ (t - θ k) / (max (θ k) (turned Y) - θ k) * (1 - θ k) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hd]
          exact mul_le_mul_of_nonneg_left hd1 (by linarith)
        linarith
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(h.mem_Icc (hk.trans (Nat.le_succ n))).1.trans hl.le, htu.1.trans hu'.2⟩
    by_cases hm : u ≤ mark n R θ
    · exact h.apart_of_min_lt ht ((min_le_min_right _ (h.monotone_farH htu.1)).trans_lt
        ((h.min_le_crest hm).trans_lt hf))
    rw [not_le] at hm
    rcases hk.lt_or_eq with e | rfl
    · exact h.apart_of_tip_lt ht
        ((h.tip_add_le_mark.trans_lt hm).trans_eq (htu.2 e).symm) hY.1.le
    rcases h.le.lt_or_eq with e | rfl
    · exact h.apart_of_tip_lt ht (by linarith [h.apply_le e (Nat.le_succ k)]) hY.1.le
    refine .inr (.inr ?_)
    rw [if_pos rfl] at hr hu
    rw [h.succ_last, affine] at hu
    rw [mark, if_pos rfl] at hm
    set d := max (θ R) (turned Y) - θ R with hd'
    have hd : 0 < d := by linarith
    have hg : (t - θ R) / d * (1 - θ R) > (1 - width R R θ) * (1 - θ R) := by linarith
    have h1θ : 0 < 1 - θ R := by linarith [h.apply_last_lt_one]
    have hg' : (1 - width R R θ) * d < t - θ R :=
      (lt_div_iff₀ hd).1 (lt_of_mul_lt_mul_right hg h1θ.le)
    have hd2 : d ≤ 1 := by
      linarith [max_le h.apply_last_lt_one.le (turned_le_one Y)]
    have hdY : turned Y - θ R ≤ d := by linarith [le_max_right (θ R) (turned Y)]
    have := mul_nonneg h.lean_pos.le hY.1.le
    unfold nearT
    nlinarith [mul_le_of_le_one_right hw.le hd2]

/-- The translate of the image of a cell lies in one interval of fibres of the window. -/
theorem cellImage_interval {k : ℕ} {p : ℝ × ℝ} (hk : k ≤ n) (hp : p ∈ cellImage n R θ k) :
    p.1 + 1 ∈ if k = 0 then Ioo (θ n) (1 + θ 1) else Ioo (1 + θ k) (1 + θ (k + 1)) := by
  obtain ⟨-, ⟨hl, hr⟩, -⟩ := hp
  unfold dstL at hl
  unfold dstR at hr
  split_ifs at hl hr ⊢ with e e'
  · exact ⟨by linarith [(h.left_mem (Y := p.2)).1.1],
      by linarith [right_le (n := n) (R := R) (θ := θ) (Y := p.2)]⟩
  · subst e'
    exact ⟨by linarith, by
      linarith [h.succ_last, max_le h.apply_last_lt_one.le (turned_le_one p.2)]⟩
  · exact ⟨by linarith, by linarith⟩

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
