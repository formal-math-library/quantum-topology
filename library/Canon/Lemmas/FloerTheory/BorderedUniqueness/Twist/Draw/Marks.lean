/-
The crossings of the fibres with the spine of a finger.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Spine
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Frame

/-!
# The marks on the spine

The fibre through the `k`th crossing of the loop cuts the spine at two marks, and every parallel,
a short way off a mark, is in the quarter of the crossing given by its side and direction.  The
two ends of the spine are the last crossing of the loop and the extra point.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsExit`: how the spine leaves a mark.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.exit_farMark`, `exit_nearMark`: at the marks.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- Coordinates about the crossing over `x + i` on the graph `f`. -/
def toLocal (x : ℝ) (i : ℤ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 - i - x, p.2 - f (p.1 - i))

/-- Where parallels leave along the ray `j`: left for positive and right for negative `c`. -/
def exitSet (j : ZMod 4) (c : ℝ) : Set (ℝ × ℝ) :=
  if c = 0 then ray j else if 0 < c then quarter j else quarter (j - 1)

/-- The numbers `e` and `v` have one sign. -/
def SameSign (e v : ℝ) : Prop :=
  (0 < e → 0 < v) ∧ (e < 0 → v < 0) ∧ (e = 0 → v = 0)

theorem SameSign.mem_exitSet_zero {c U V : ℝ} (hU : 0 < U) (hV : SameSign c V) :
    (U, V) ∈ exitSet 0 c := by
  obtain ⟨a, b, e⟩ := hV
  rcases lt_trichotomy c 0 with q | q | q
  · simp [exitSet, q.ne, q.not_gt, quarter, hU, b q, show (-1 : ZMod 4) = 3 from rfl,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]
  · simp [exitSet, q, ray, hU, e q]
  · simp [exitSet, q.ne', q, quarter, hU, a q]

theorem SameSign.mem_exitSet_two {c U V : ℝ} (hU : U < 0) (hV : SameSign (-c) V) :
    (U, V) ∈ exitSet 2 c := by
  obtain ⟨a, b, e⟩ := hV
  rcases lt_trichotomy c 0 with q | q | q
  · simp [exitSet, q.ne, q.not_gt, quarter, hU, a (neg_pos.2 q), show (2 : ZMod 4) - 1 = 1 from rfl,
      show (1 : ZMod 4) ≠ 0 by decide]
  · simp [exitSet, q, ray, hU, e (by simp [q]), show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide]
  · simp [exitSet, q.ne', q, quarter, hU, b (neg_neg_iff_pos.2 q),
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide]

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- From the parameter `a`, in the direction of the sign `σ`, the spine leaves the crossing over
`θ k + i` on the graph `f` along the ray `j`, and its parallels beside it. -/
def IsExit (a σ : ℝ) (k : ℕ) (f : ℝ → ℝ) (i : ℤ) (j : ZMod 4) : Prop :=
  spine n R θ 0 a = (θ k + i, f (θ k)) ∧ ∃ δ > 0, δ ≤ width n R θ / 4 ∧ ∀ e τ : ℝ,
    |e| ≤ δ → 3 * |e| ≤ σ * (τ - a) → 0 < σ * (τ - a) → σ * (τ - a) ≤ δ →
      toLocal (θ k) i f (spine n R θ e τ) ∈ exitSet j (σ * e)

variable {n R : ℕ} {θ : ℕ → ℝ}

namespace IsKnots

variable (h : IsKnots n R θ)
include h

/-- The far side compared with its graph. -/
theorem farH_compare {u Y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hY : Y ≤ 1 / 2) :
    (u + 1 < farT n R θ Y → farH n R θ u < Y) ∧ (farT n R θ Y < u + 1 → Y < farH n R θ u) ∧
      (farT n R θ Y = u + 1 → Y = farH n R θ u) := by
  rcases lt_trichotomy Y (farH n R θ u) with q | q | q
  · have := h.farT_lt_of_lt_farH hu hY q
    exact ⟨fun e => by linarith, fun _ => q, fun e => by linarith⟩
  · have := h.farT_farH hu (q ▸ hY)
    rw [← q] at this
    exact ⟨fun e => by linarith, fun e => by linarith, fun _ => q⟩
  · have := h.lt_farT_of_farH_lt hu (q.le.trans hY) q
    exact ⟨fun _ => q, fun e => by linarith, fun e => by linarith⟩

/-- The near side over `t + 1`. -/
theorem nearT_nearH {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : nearH n R θ t ≤ 1 / 2) :
    nearT n R θ (nearH n R θ t) = t + 1 := by
  have hc := (h.copyH_lt_nearH_lt_farH ht).1
  rw [copyH] at hc
  rw [nearT, turned_of_mem ⟨by linarith [ht.1], hy⟩]
  have e : nearH n R θ t * (4 - lean n R θ) = t + 2 - root n θ - 2 * width n R θ :=
    div_mul_cancel₀ _ (by linarith [h.lean_lt_one])
  linarith

/-- The near side compared with its graph. -/
theorem nearH_compare {u Y : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ Y) (hY : Y ≤ 1 / 2) :
    (u + 1 < nearT n R θ Y → nearH n R θ u < Y) ∧ (nearT n R θ Y < u + 1 → Y < nearH n R θ u) ∧
      (nearT n R θ Y = u + 1 → Y = nearH n R θ u) := by
  rcases lt_trichotomy Y (nearH n R θ u) with q | q | q
  · have := h.nearT_lt_of_lt_nearH hu h0 hY q
    exact ⟨fun e => by linarith, fun _ => q, fun e => by linarith⟩
  · have := h.nearT_nearH hu (q ▸ hY)
    rw [← q] at this
    exact ⟨fun e => by linarith, fun e => by linarith, fun _ => q⟩
  · have := h.lt_nearT_of_nearH_lt hu hY q
    exact ⟨fun _ => q, fun e => by linarith, fun e => by linarith⟩

omit h in
/-- The far side grows at least as the lean. -/
theorem farT_add_le {x y : ℝ} (hxy : x ≤ y) :
    farT n R θ x + lean n R θ * (y - x) ≤ farT n R θ y := by
  unfold farT
  linarith [monotone_turned hxy]

omit h in
/-- The near side is straight where the shear turns. -/
theorem nearT_sub_nearT {x y : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (1 / 2))
    (hy : y ∈ Icc (1 / 4 : ℝ) (1 / 2)) :
    nearT n R θ y - nearT n R θ x = (4 - lean n R θ) * (y - x) := by
  rw [nearT, nearT, turned_of_mem hx, turned_of_mem hy]
  ring

/-- An inset in the parameter outweighs a shift sideways. -/
theorem shift_lt_inset {e d : ℝ} (hd : 0 < d) (hd' : 15 * top n R θ * |e| - |e| ≤ d) :
    5 * width n R θ * |e| < lean n R θ * d := by
  have hl := h.lean_pos
  rcases eq_or_ne e 0 with rfl | hne
  · rw [abs_zero, mul_zero]
    exact mul_pos hl hd
  · have q0 := mul_pos h.margins.1 (abs_pos.2 hne)
    have q1 := mul_le_mul_of_nonneg_right h.lean_le (abs_nonneg e)
    calc 5 * width n R θ * |e|
        < 15 * (lean n R θ * top n R θ) * |e| - lean n R θ * |e| := by
          rw [h.lean_mul_top]
          linarith
      _ = lean n R θ * (15 * top n R θ * |e| - |e|) := by ring
      _ ≤ lean n R θ * d := mul_le_mul_of_nonneg_left hd' hl.le

variable {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ R)
include hk hk'

theorem crossing_bounds :
    θ k ∈ Icc (0 : ℝ) 1 ∧ θ k + 8 * width n R θ ≤ tip n R θ ∧ 0 < θ k ∧
      1 / 4 < nearH n R θ (θ k) ∧ nearH n R θ (θ k) < farH n R θ (θ k) ∧
      farH n R θ (θ k) < top n R θ := by
  have hkn := hk'.trans h.le
  obtain ⟨hw, -, -, h3, -⟩ := h.margins
  have hI := h.mem_Icc (hkn.trans (Nat.le_succ n))
  have hle := h.apply_le hk' (h.le.trans (Nat.le_succ n))
  obtain ⟨hc, hc'⟩ := h.copyH_lt_nearH_lt_farH hI
  rw [copyH] at hc
  refine ⟨hI, by linarith, h.zero ▸ h.apply_lt hk (hkn.trans (Nat.le_succ n)),
    by linarith [hI.1], hc', ?_⟩
  rw [← h.farH_tip]
  exact div_lt_div_of_pos_right (by linarith) (by linarith [h.lean_pos])

/-- Where the marks are. -/
theorem mark_spec :
    farMark n R θ k ∈ Ioo (1 / 5 : ℝ) (2 / 5) ∧ nearMark n R θ k ∈ Ioo (3 / 5 : ℝ) (4 / 5) ∧
      top n R θ * (5 * farMark n R θ k - 1) = farH n R θ (θ k) ∧
      top n R θ * (4 - 5 * nearMark n R θ k) = nearH n R θ (θ k) := by
  obtain ⟨-, -, -, hN, hNF, hF⟩ := h.crossing_bounds hk hk'
  have hT := h.top_mem.1
  have f1 : farH n R θ (θ k) / top n R θ < 1 := (div_lt_one (by linarith)).2 hF
  have f0 : 0 < farH n R θ (θ k) / top n R θ := div_pos (by linarith) (by linarith)
  have n1 : nearH n R θ (θ k) / top n R θ < 1 := (div_lt_one (by linarith)).2 (hNF.trans hF)
  have n0 : 0 < nearH n R θ (θ k) / top n R θ := div_pos (by linarith) (by linarith)
  rw [farMark, if_neg (by omega), nearMark, if_neg (by omega)]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
    field_simp <;> ring

theorem spine_farMark :
    spine n R θ 0 (farMark n R θ k) = (θ k + 1, farH n R θ (θ k)) := by
  obtain ⟨⟨a, b⟩, -, e, -⟩ := h.mark_spec hk hk'
  obtain ⟨hI, -, -, -, -, hF⟩ := h.crossing_bounds hk hk'
  rcases spine_cases (n := n) (R := R) (θ := θ) (e := 0) (τ := farMark n R θ k)
    ⟨by linarith, by linarith⟩ with ⟨q, -⟩ | ⟨-, qY, qT⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩
  pick_goal 2
  · rw [zero_add, e] at qY
    rw [zero_mul, sub_zero, qY, h.farT_farH hI (hF.le.trans h.top_mem.2.le)] at qT
    exact Prod.ext qT qY
  all_goals first | linarith | linarith [q.1]

theorem spine_nearMark :
    spine n R θ 0 (nearMark n R θ k) = (θ k + 1, nearH n R θ (θ k)) := by
  obtain ⟨-, ⟨a, b⟩, -, e⟩ := h.mark_spec hk hk'
  obtain ⟨hI, -, -, -, hNF, hF⟩ := h.crossing_bounds hk hk'
  rcases spine_cases (n := n) (R := R) (θ := θ) (e := 0) (τ := nearMark n R θ k)
    ⟨by linarith, by linarith⟩ with ⟨q, -⟩ | ⟨q, -⟩ | ⟨q, -⟩ | ⟨-, qY, qT⟩ | ⟨q, -⟩
  pick_goal 4
  · rw [zero_add, e] at qY
    rw [zero_mul, add_zero, qY, h.nearT_nearH hI (by linarith [h.top_mem.2])] at qT
    exact Prod.ext qT qY
  all_goals first | linarith | linarith [q.2]

variable {e τ : ℝ} (he : |e| ≤ width n R θ / 4) (hτ : τ ∈ Icc (0 : ℝ) 1)
include he hτ

/-- Outside the two marks a parallel is left of the fibre. -/
theorem spine_lt_of_outer
    (ho : τ + 3 * |e| ≤ farMark n R θ k ∧ τ < farMark n R θ k ∨
      nearMark n R θ k + 3 * |e| ≤ τ ∧ nearMark n R θ k < τ) :
    (spine n R θ e τ).1 < 1 + θ k := by
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  obtain ⟨hI, htip, h0, hN, hNF, hF⟩ := h.crossing_bounds hk hk'
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, eF, eN⟩ := h.mark_spec hk hk'
  obtain ⟨⟨-, hS⟩, -⟩ := h.spine_sub_turned_mem he hτ
  obtain ⟨g0, g1⟩ := h.gap_mem he hτ
  obtain ⟨hY, hY2, hY0⟩ := h.spineY_mem he hτ
  obtain ⟨e0, e1⟩ := abs_le.1 he
  have hT := h.top_mem
  have hae := le_abs_self e
  have hae' := neg_abs_le e
  have hlean := h.lean_le
  have hlean1 := h.lean_lt_one
  have hground : spineY n R θ e τ ≤ 1 / 4 → (spine n R θ e τ).1 < 1 + θ k := fun q => by
    rw [turned_of_le q] at hS
    linarith
  set Y := spineY n R θ e τ with hYd
  have heG : |e * (nearT n R θ Y - farT n R θ Y)| ≤ |e| * (5 * width n R θ) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ nearT n R θ Y - farT n R θ Y)]
    exact mul_le_mul_of_nonneg_left g1 (abs_nonneg e)
  obtain ⟨G0, G1⟩ := abs_le.1 heG
  rcases spine_cases (n := n) (R := R) (θ := θ) (e := e) hτ with ⟨-, qY, -⟩ | ⟨p, qY, qT⟩ |
    ⟨p, -, -⟩ | ⟨p, qY, qT⟩ | ⟨-, qY, -⟩
  · exact hground (by linarith [hYd])
  · rw [← hYd] at qY qT
    obtain ⟨o, o'⟩ := ho.resolve_right fun o => by linarith [o.2, p.2]
    have hd' := mul_le_mul_of_nonneg_left o (by linarith : (0 : ℝ) ≤ 5 * top n R θ)
    have hd : 15 * top n R θ * |e| - |e| ≤ farH n R θ (θ k) - Y := by linarith
    have hlt : Y < farH n R θ (θ k) := by
      rcases eq_or_ne e 0 with rfl | hne
      · linarith [mul_lt_mul_of_pos_left o' (by linarith : (0 : ℝ) < 5 * top n R θ)]
      · linarith [mul_pos (show 0 < 15 * top n R θ - 1 by linarith) (abs_pos.2 hne)]
    have := h.shift_lt_inset (sub_pos.2 hlt) hd
    linarith [farT_add_le (n := n) (R := R) (θ := θ) hlt.le, h.farT_farH hI (hF.le.trans hT.2.le)]
  · rcases ho with ⟨-, o⟩ | ⟨-, o⟩
    · linarith [p.1]
    · linarith [p.2]
  · rw [← hYd] at qY qT
    obtain ⟨o, o'⟩ := ho.resolve_left fun o => by linarith [o.2, p.1]
    by_cases r : Y ≤ 1 / 4
    · exact hground r
    have hd' := mul_le_mul_of_nonneg_left o (by linarith : (0 : ℝ) ≤ 5 * top n R θ)
    have hd : 15 * top n R θ * |e| - |e| ≤ nearH n R θ (θ k) - Y := by linarith
    have hlt : Y < nearH n R θ (θ k) := by
      rcases eq_or_ne e 0 with rfl | hne
      · linarith [mul_lt_mul_of_pos_left o' (by linarith : (0 : ℝ) < 5 * top n R θ)]
      · linarith [mul_pos (show 0 < 15 * top n R θ - 1 by linarith) (abs_pos.2 hne)]
    have := h.shift_lt_inset (sub_pos.2 hlt) hd
    have hslope := nearT_sub_nearT (n := n) (R := R) (θ := θ) (x := Y)
      (y := nearH n R θ (θ k)) ⟨(not_le.1 r).le, hY2.le⟩ ⟨by linarith, by linarith [hT.2]⟩
    have := mul_le_mul_of_nonneg_right (show lean n R θ ≤ 4 - lean n R θ by linarith)
      (sub_pos.2 hlt).le
    linarith [h.nearT_nearH hI (by linarith [hT.2])]
  · exact hground (by linarith [hYd])

/-- Between the two marks a parallel is right of the fibre. -/
theorem lt_spine_of_inner (hf : farMark n R θ k + 3 * |e| ≤ τ ∧ farMark n R θ k < τ)
    (hn : τ + 3 * |e| ≤ nearMark n R θ k ∧ τ < nearMark n R θ k) :
    1 + θ k < (spine n R θ e τ).1 := by
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  obtain ⟨hI, htip, h0, hN, hNF, hF⟩ := h.crossing_bounds hk hk'
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, eF, eN⟩ := h.mark_spec hk hk'
  obtain ⟨g0, g1⟩ := h.gap_mem he hτ
  obtain ⟨hY, hY2, hY0⟩ := h.spineY_mem he hτ
  obtain ⟨e0, e1⟩ := abs_le.1 he
  have hT := h.top_mem
  have hae := le_abs_self e
  have hae' := neg_abs_le e
  have hlean := h.lean_le
  have hlean1 := h.lean_lt_one
  set Y := spineY n R θ e τ with hYd
  have heG : |e * (nearT n R θ Y - farT n R θ Y)| ≤ |e| * (5 * width n R θ) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ nearT n R θ Y - farT n R θ Y)]
    exact mul_le_mul_of_nonneg_left g1 (abs_nonneg e)
  obtain ⟨G0, G1⟩ := abs_le.1 heG
  rcases spine_cases (n := n) (R := R) (θ := θ) (e := e) hτ with ⟨p, -, -⟩ | ⟨p, qY, qT⟩ |
    ⟨p, qY, qT⟩ | ⟨p, qY, qT⟩ | ⟨p, -, -⟩
  · linarith [hf.2]
  · rw [← hYd] at qY qT
    have hd' := mul_le_mul_of_nonneg_left hf.1 (by linarith : (0 : ℝ) ≤ 5 * top n R θ)
    have hd : 15 * top n R θ * |e| - |e| ≤ Y - farH n R θ (θ k) := by linarith
    have hlt : farH n R θ (θ k) < Y := by
      rcases eq_or_ne e 0 with rfl | hne
      · linarith [mul_lt_mul_of_pos_left hf.2 (by linarith : (0 : ℝ) < 5 * top n R θ)]
      · linarith [mul_pos (show 0 < 15 * top n R θ - 1 by linarith) (abs_pos.2 hne)]
    have := h.shift_lt_inset (sub_pos.2 hlt) hd
    linarith [farT_add_le (n := n) (R := R) (θ := θ) hlt.le, h.farT_farH hI (hF.le.trans hT.2.le)]
  · rw [← hYd] at qY qT
    set G := nearT n R θ Y - farT n R θ Y with hG
    set σ := (1 + 2 * e) * (5 * τ - 2) - e with hσd
    have hσ : -|e| ≤ σ := by
      have := mul_nonneg (show 0 ≤ 1 + 2 * e by linarith)
        (show 0 ≤ 5 * τ - 2 by linarith [p.1])
      linarith
    have hσG : -(5 * width n R θ * |e|) ≤ σ * G := by
      have := mul_le_mul_of_nonneg_right hσ (show 0 ≤ G by linarith)
      linarith [mul_le_mul_of_nonneg_left g1 (abs_nonneg e)]
    have he5 : 5 * width n R θ * |e| ≤ 5 * width n R θ * (1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hl := mul_le_mul_of_nonneg_left hlean1.le (show 0 ≤ width n R θ / 4 by linarith)
    have hmono := h.strictMono_farT.monotone
      (show top n R θ - width n R θ / 4 ≤ Y by linarith)
    have hturn := turned_add_le (top n R θ - width n R θ / 4) (x := width n R θ / 4) (by linarith)
    rw [sub_add_cancel] at hturn
    have hdiff : farT n R θ (top n R θ) ≤
        farT n R θ (top n R θ - width n R θ / 4) + 2 * width n R θ := by
      unfold farT
      linarith
    linarith [h.farT_top]
  · rw [← hYd] at qY qT
    have hd' := mul_le_mul_of_nonneg_left hn.1 (by linarith : (0 : ℝ) ≤ 5 * top n R θ)
    have hd : 15 * top n R θ * |e| - |e| ≤ Y - nearH n R θ (θ k) := by linarith
    have hlt : nearH n R θ (θ k) < Y := by
      rcases eq_or_ne e 0 with rfl | hne
      · linarith [mul_lt_mul_of_pos_left hn.2 (by linarith : (0 : ℝ) < 5 * top n R θ)]
      · linarith [mul_pos (show 0 < 15 * top n R θ - 1 by linarith) (abs_pos.2 hne)]
    have := h.shift_lt_inset (sub_pos.2 hlt) hd
    have hslope := nearT_sub_nearT (n := n) (R := R) (θ := θ) (x := nearH n R θ (θ k))
      (y := Y) ⟨by linarith, by linarith [hT.2]⟩ ⟨by linarith, hY2.le⟩
    have := mul_le_mul_of_nonneg_right (show lean n R θ ≤ 4 - lean n R θ by linarith)
      (sub_pos.2 hlt).le
    linarith [h.nearT_nearH hI (by linarith [hT.2])]
  · linarith [hn.2]

omit he hτ

/-- Near a mark a parallel is within a small distance of the fibre. -/
theorem exists_radius {a lo hi : ℝ} (ha : a ∈ Ioo lo hi) (hT : (spine n R θ 0 a).1 = θ k + 1) :
    ∃ δ > 0, δ ≤ width n R θ / 4 ∧ lo < a - δ ∧ a + δ < hi ∧
      ∀ e τ : ℝ, |e| ≤ δ → |τ - a| ≤ δ → (spine n R θ e τ).1 - 1 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hI, htip, h0, -⟩ := h.crossing_bounds hk hk'
  have h1 : θ k < 1 := (h.apply_le (hk'.trans h.le) (Nat.le_succ n)).trans_lt h.apply_last_lt_one
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1
    ((continuous_fst.comp (continuous_spine (n := n) (R := R) (θ := θ))).continuousAt
      (x := ((0 : ℝ), a))) (min (θ k) (1 - θ k)) (lt_min h0 (by linarith))
  refine ⟨min (min (ε / 2) (width n R θ / 4)) (min ((a - lo) / 2) ((hi - a) / 2)),
    lt_min (lt_min (by linarith) (by linarith [h.margins.1]))
      (lt_min (by linarith [ha.1]) (by linarith [ha.2])),
    (min_le_left _ _).trans (min_le_right _ _), ?_, ?_, fun e τ he hτ => ?_⟩
  · linarith [(min_le_right (min (ε / 2) (width n R θ / 4))
      (min ((a - lo) / 2) ((hi - a) / 2))).trans (min_le_left _ _), ha.1]
  · linarith [(min_le_right (min (ε / 2) (width n R θ / 4))
      (min ((a - lo) / 2) ((hi - a) / 2))).trans (min_le_right _ _), ha.2]
  · have hb := (min_le_left (min (ε / 2) (width n R θ / 4))
      (min ((a - lo) / 2) ((hi - a) / 2))).trans (min_le_left _ _)
    have := hball (x := (e, τ)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (by linarith) (by linarith))
    simp only [Function.comp_apply, Real.dist_eq, hT, abs_lt] at this
    constructor <;>
      linarith [min_le_left (θ k) (1 - θ k), min_le_right (θ k) (1 - θ k), this.1, this.2]

/-- At a mark on the far side. -/
theorem exit_farMark :
    IsExit n R θ (farMark n R θ k) 1 k (farH n R θ) 1 0 ∧
      IsExit n R θ (farMark n R θ k) (-1) k (farH n R θ) 1 2 := by
  obtain ⟨hm, ⟨a', -⟩, -, -⟩ := h.mark_spec hk hk'
  have e0 := h.spine_farMark hk hk'
  obtain ⟨δ, hδ, hδw, hlo, hhi, hu⟩ := h.exists_radius hk hk' hm (congrArg Prod.fst e0)
  have hV : ∀ e τ : ℝ, |e| ≤ δ → |τ - farMark n R θ k| ≤ δ →
      τ ∈ Icc (0 : ℝ) 1 ∧
        SameSign e ((spine n R θ e τ).2 - farH n R θ ((spine n R θ e τ).1 - 1)) := by
    intro e τ he hτ
    obtain ⟨t1, t2⟩ := abs_le.1 hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨g0, -⟩ := h.gap_mem (he.trans hδw) hτI
    obtain ⟨-, hY2, -⟩ := h.spineY_mem (he.trans hδw) hτI
    obtain ⟨c1, c2, c3⟩ := h.farH_compare (hu e τ he hτ) hY2.le
    refine ⟨hτI, ?_⟩
    rcases spine_cases (n := n) (R := R) (θ := θ) (e := e) hτI with ⟨p, -, -⟩ | ⟨-, -, qT⟩ |
      ⟨p, -, -⟩ | ⟨p, -, -⟩ | ⟨p, -, -⟩
    · linarith
    · have hg : 0 < nearT n R θ (spineY n R θ e τ) - farT n R θ (spineY n R θ e τ) := by
        linarith [h.margins.1]
      refine ⟨fun q => sub_pos.2 (c1 ?_), fun q => sub_neg.2 (c2 ?_),
        fun q => sub_eq_zero.2 (c3 ?_)⟩
      · linarith [mul_pos q hg]
      · linarith [mul_neg_of_neg_of_pos q hg]
      · rw [qT, q]; ring
    · linarith [p.1]
    · linarith [p.1]
    · linarith
  refine ⟨⟨by simpa using e0, δ, hδ, hδw, fun e τ he h3 hp hle => ?_⟩,
    ⟨by simpa using e0, δ, hδ, hδw, fun e τ he h3 hp hle => ?_⟩⟩
  · obtain ⟨hτ, hs⟩ := hV e τ he (abs_le.2 ⟨by linarith, by linarith⟩)
    have hlt := h.lt_spine_of_inner hk hk' (he.trans hδw) hτ ⟨by linarith, by linarith⟩
      ⟨by linarith [abs_nonneg e], by linarith [hm.2]⟩
    exact SameSign.mem_exitSet_zero (by simp; linarith) (by simpa using hs)
  · obtain ⟨hτ, hs⟩ := hV e τ he (abs_le.2 ⟨by linarith, by linarith⟩)
    have hlt := h.spine_lt_of_outer hk hk' (he.trans hδw) hτ (.inl ⟨by linarith, by linarith⟩)
    exact SameSign.mem_exitSet_two (by simp; linarith) (by simpa using hs)

/-- At a mark on the near side. -/
theorem exit_nearMark :
    IsExit n R θ (nearMark n R θ k) 1 k (nearH n R θ) 1 2 ∧
      IsExit n R θ (nearMark n R θ k) (-1) k (nearH n R θ) 1 0 := by
  obtain ⟨⟨-, b⟩, hm, -, -⟩ := h.mark_spec hk hk'
  have e0 := h.spine_nearMark hk hk'
  obtain ⟨δ, hδ, hδw, hlo, hhi, hu⟩ := h.exists_radius hk hk' hm (congrArg Prod.fst e0)
  have hV : ∀ e τ : ℝ, |e| ≤ δ → |τ - nearMark n R θ k| ≤ δ →
      τ ∈ Icc (0 : ℝ) 1 ∧
        SameSign (-e) ((spine n R θ e τ).2 - nearH n R θ ((spine n R θ e τ).1 - 1)) := by
    intro e τ he hτ
    obtain ⟨t1, t2⟩ := abs_le.1 hτ
    have hτI : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨g0, -⟩ := h.gap_mem (he.trans hδw) hτI
    obtain ⟨hY, hY2, -⟩ := h.spineY_mem (he.trans hδw) hτI
    have hu' := hu e τ he hτ
    refine ⟨hτI, ?_⟩
    rcases spine_cases (n := n) (R := R) (θ := θ) (e := e) hτI with ⟨p, -, -⟩ | ⟨p, -, -⟩ |
      ⟨p, -, -⟩ | ⟨p, qY, qT⟩ | ⟨p, -, -⟩
    · linarith
    · linarith [p.2]
    · linarith [p.2]
    · have hg : 0 < nearT n R θ (spineY n R θ e τ) - farT n R θ (spineY n R θ e τ) := by
        linarith [h.margins.1]
      have hY0 : 0 ≤ spineY n R θ e τ := by
        by_contra! hc
        have hb := (h.spine_sub_turned_mem (he.trans hδw) hτI).2.2.1 (by linarith)
        rw [turned_of_le (by linarith)] at hb
        linarith [hu'.1]
      obtain ⟨c1, c2, c3⟩ := h.nearH_compare hu' hY0 hY2.le
      refine ⟨fun q => sub_pos.2 (c1 ?_), fun q => sub_neg.2 (c2 ?_),
        fun q => sub_eq_zero.2 (c3 ?_)⟩
      · linarith [mul_neg_of_neg_of_pos (neg_pos.1 q) hg]
      · linarith [mul_pos (neg_lt_zero.1 q) hg]
      · rw [qT, neg_eq_zero.1 q]; ring
    · linarith
  refine ⟨⟨by simpa using e0, δ, hδ, hδw, fun e τ he h3 hp hle => ?_⟩,
    ⟨by simpa using e0, δ, hδ, hδw, fun e τ he h3 hp hle => ?_⟩⟩
  · obtain ⟨hτ, hs⟩ := hV e τ he (abs_le.2 ⟨by linarith, by linarith⟩)
    have hlt := h.spine_lt_of_outer hk hk' (he.trans hδw) hτ (.inr ⟨by linarith, by linarith⟩)
    exact SameSign.mem_exitSet_two (by simp; linarith) (by simpa using hs)
  · obtain ⟨hτ, hs⟩ := hV e τ he (abs_le.2 ⟨by linarith, by linarith⟩)
    have hlt := h.lt_spine_of_inner hk hk' (he.trans hδw) hτ
      ⟨by linarith [abs_nonneg e, hm.1], by linarith [hm.1, abs_nonneg e]⟩
      ⟨by linarith, by linarith⟩
    exact SameSign.mem_exitSet_zero (by simp; linarith) (by simpa using hs)

omit hk hk' in
/-- At the two ends. -/
theorem exit_ends :
    IsExit n R θ 0 1 n (fun _ => 0) 0 0 ∧ IsExit n R θ 1 (-1) 0 (fun _ => 0) 1 2 := by
  have hw := h.margins.1
  have hw1 : width n R θ ≤ 1 / 16 := by
    linarith [h.margins.2.1, h.margins.2.2.1, h.margins.2.2.2.2.2.2.1]
  have he0 : |(0 : ℝ)| ≤ width n R θ / 4 := by rw [abs_zero]; linarith
  have key : ∀ e τ : ℝ, |e| ≤ width n R θ / 4 → τ ∈ Icc (0 : ℝ) 1 →
      (τ ≤ 1 / 5 ∨ 4 / 5 ≤ τ) → spineY n R θ e τ = e ∧
        (spine n R θ e τ).1 ∈ Icc (θ n) 1 ∧ (0 < τ → θ n < (spine n R θ e τ).1) ∧
          (τ < 1 → (spine n R θ e τ).1 < 1) := by
    intro e τ he hτ hside
    have hY : spineY n R θ e τ = e := by
      rcases spine_cases (n := n) (R := R) (θ := θ) (e := e) hτ with ⟨-, q, -⟩ | ⟨p, q, -⟩ |
        ⟨p, -, -⟩ | ⟨p, q, -⟩ | ⟨-, q, -⟩
      · exact q
      · obtain rfl : τ = 1 / 5 := le_antisymm (hside.resolve_right (by linarith [p.2])) p.1
        rw [q]; ring
      · rcases hside with r | r <;> linarith [p.1, p.2]
      · obtain rfl : τ = 4 / 5 := le_antisymm p.2 (hside.resolve_left (by linarith [p.1]))
        rw [q]; ring
      · exact q
    obtain ⟨a, b, c, -⟩ := h.spine_sub_turned_mem he hτ
    rw [hY, turned_of_le (by linarith [le_abs_self e]), sub_zero] at a b c
    exact ⟨hY, a, b, c⟩
  have hsign : ∀ e : ℝ, SameSign e (e - 0) := fun e =>
    ⟨fun q => by simpa using q, fun q => by simpa using q, fun q => by simpa using q⟩
  refine ⟨⟨?_, width n R θ / 4, by linarith, le_rfl, fun e τ he h3 hp hle => ?_⟩,
    ⟨?_, width n R θ / 4, by linarith, le_rfl, fun e τ he h3 hp hle => ?_⟩⟩
  · simp [spine, spineY, clip_of_nonpos]
  · rw [one_mul, sub_zero] at h3 hp hle
    obtain ⟨hY, -, hlt, -⟩ := key e τ he ⟨hp.le, by linarith⟩ (.inl (by linarith))
    refine SameSign.mem_exitSet_zero (by simp; linarith [hlt hp]) ?_
    have : (spine n R θ e τ).2 = e := hY
    simpa [this] using hsign e
  · refine Prod.ext ?_ ?_
    · simp [spine, spineY, clip_of_one_le, h.zero, show (5 : ℝ) - 4 = 1 by norm_num]
    · norm_num [spine, spineY, clip_of_one_le]
  · obtain ⟨hY, -, -, hlt⟩ := key e τ he ⟨by linarith, by linarith⟩ (.inr (by linarith))
    refine SameSign.mem_exitSet_two (by simp [h.zero]; linarith [hlt (by linarith)]) ?_
    have : (spine n R θ e τ).2 = e := hY
    simpa [this] using hsign e

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
