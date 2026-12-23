/-
A line along the raised loop of a fingered twisted collar and its parallels.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Picture

/-!
# The spine of the finger

The loop from its last crossing along the finger back to the extra point is a line, the spine, with
parameter in `[0, 1]`: two parts on the ground, the two sides and the tip.  Shifted parallels of it
on the outside and on the inside miss the new curves, and the fibres cut it at the marks.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.spine`: the spine and its parallels.
* `FloerTheory.BorderedUniqueness.FingerDrawing.farMark`, `nearMark`: the crossings on it.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.spine_free`: the parallels are free.
* `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.spine_lt_of_outer`,
  `FloerTheory.BorderedUniqueness.FingerDrawing.IsKnots.lt_spine_of_inner`: between the marks.
-/

open Set

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

variable (n R : ℕ) (θ : ℕ → ℝ)

/-- The height of the parallel `e` of the spine at `τ`. -/
def spineY (e τ : ℝ) : ℝ :=
  e + top n R θ * (clip (5 * τ - 1) - clip (5 * τ - 3))

/-- The parallel `e` of the spine: outside for positive and inside for negative `e`. -/
def spine (e τ : ℝ) : ℝ × ℝ :=
  ((1 - clip (5 * τ)) * θ n + (clip (5 * τ) - clip (5 * τ - 4)) *
      (farT n R θ (spineY n R θ e τ) + ((1 + 2 * e) * clip (5 * τ - 2) - e) *
        (nearT n R θ (spineY n R θ e τ) - farT n R θ (spineY n R θ e τ))) +
      clip (5 * τ - 4),
    spineY n R θ e τ)

/-- The parameter of the crossing of the far side with the `k`th fibre. -/
def farMark (k : ℕ) : ℝ :=
  if k = 0 then 0 else (1 + farH n R θ (θ k) / top n R θ) / 5

/-- The parameter of the crossing of the near side with the `k`th fibre. -/
def nearMark (k : ℕ) : ℝ :=
  if k = 0 then 1 else (4 - nearH n R θ (θ k) / top n R θ) / 5

variable {n R : ℕ} {θ : ℕ → ℝ}

theorem continuous_spine : Continuous fun p : ℝ × ℝ => spine n R θ p.1 p.2 := by
  have : Continuous clip := by unfold clip; fun_prop
  unfold spine spineY
  fun_prop

/-- Shifting up raises the turned height at most four times as much. -/
theorem turned_add_le (y : ℝ) {x : ℝ} (hx : 0 ≤ x) : turned (y + x) ≤ turned y + 4 * x := by
  refine max_le (by linarith [turned_nonneg y]) ?_
  rcases le_total 1 (4 * y - 1) with q | q
  · rw [turned, min_eq_left q, max_eq_right zero_le_one]
    linarith [min_le_left (1 : ℝ) (4 * (y + x) - 1)]
  · rw [turned, min_eq_right q]
    linarith [min_le_right (1 : ℝ) (4 * (y + x) - 1), le_max_right (0 : ℝ) (4 * y - 1)]

namespace IsKnots

variable (h : IsKnots n R θ) {e τ : ℝ}
include h

omit h in
/-- The five parts of a parallel. -/
theorem spine_cases (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let Y := spineY n R θ e τ
    let G := nearT n R θ Y - farT n R θ Y
    (τ ≤ 1 / 5 ∧ Y = e ∧ (spine n R θ e τ).1 =
        (1 - 5 * τ) * θ n + 5 * τ * (farT n R θ Y - e * G)) ∨
    (τ ∈ Icc (1 / 5) (2 / 5) ∧ Y = e + top n R θ * (5 * τ - 1) ∧
        (spine n R θ e τ).1 = farT n R θ Y - e * G) ∨
    (τ ∈ Icc (2 / 5) (3 / 5) ∧ Y = e + top n R θ ∧
        (spine n R θ e τ).1 = farT n R θ Y + ((1 + 2 * e) * (5 * τ - 2) - e) * G) ∨
    (τ ∈ Icc (3 / 5) (4 / 5) ∧ Y = e + top n R θ * (4 - 5 * τ) ∧
        (spine n R θ e τ).1 = nearT n R θ Y + e * G) ∨
    (4 / 5 ≤ τ ∧ Y = e ∧ (spine n R θ e τ).1 =
        (5 - 5 * τ) * (nearT n R θ Y + e * G) + (5 * τ - 4)) := by
  obtain ⟨h0, h1⟩ := hτ
  have hlo : ∀ c : ℝ, 5 * τ ≤ c → clip (5 * τ - c) = 0 := fun c q =>
    clip_of_nonpos (by linarith)
  have hhi : ∀ c : ℝ, c + 1 ≤ 5 * τ → clip (5 * τ - c) = 1 := fun c q =>
    clip_of_one_le (by linarith)
  have hmid : ∀ c : ℝ, c ≤ 5 * τ → 5 * τ ≤ c + 1 → clip (5 * τ - c) = 5 * τ - c := fun c q q' =>
    clip_of_mem ⟨by linarith, by linarith⟩
  by_cases q1 : τ ≤ 1 / 5
  · refine .inl ⟨q1, ?_, ?_⟩ <;>
      simp only [spine, spineY, clip_of_mem (x := 5 * τ) ⟨by linarith, by linarith⟩,
        hlo 1 (by linarith), hlo 2 (by linarith), hlo 3 (by linarith), hlo 4 (by linarith)] <;> ring
  have c0 : clip (5 * τ) = 1 := clip_of_one_le (by linarith)
  by_cases q2 : τ ≤ 2 / 5
  · refine .inr (.inl ⟨⟨by linarith, q2⟩, ?_, ?_⟩) <;>
      simp only [spine, spineY, c0, hmid 1 (by linarith) (by linarith), hlo 2 (by linarith),
        hlo 3 (by linarith), hlo 4 (by linarith)] <;> ring
  by_cases q3 : τ ≤ 3 / 5
  · refine .inr (.inr (.inl ⟨⟨by linarith, q3⟩, ?_, ?_⟩)) <;>
      simp only [spine, spineY, c0, hhi 1 (by linarith), hmid 2 (by linarith) (by linarith),
        hlo 3 (by linarith), hlo 4 (by linarith)] <;> ring
  by_cases q4 : τ ≤ 4 / 5
  · refine .inr (.inr (.inr (.inl ⟨⟨by linarith, q4⟩, ?_, ?_⟩))) <;>
      simp only [spine, spineY, c0, hhi 1 (by linarith), hhi 2 (by linarith),
        hmid 3 (by linarith) (by linarith), hlo 4 (by linarith)] <;> ring
  · refine .inr (.inr (.inr (.inr ⟨by linarith, ?_, ?_⟩))) <;>
      simp only [spine, spineY, c0, hhi 1 (by linarith), hhi 2 (by linarith),
        hhi 3 (by linarith), hmid 4 (by linarith) (by linarith)] <;> ring

variable (he : |e| ≤ width n R θ / 4) (hτ : τ ∈ Icc (0 : ℝ) 1)
include he hτ

/-- The height stays between the parallel ground and tip. -/
theorem spineY_mem :
    spineY n R θ e τ ∈ Icc e (e + top n R θ) ∧ spineY n R θ e τ < 1 / 2 ∧
      -(1 / 2) < spineY n R θ e τ := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -, -⟩ := h.margins
  have hT := h.top_mem
  obtain ⟨a, b⟩ := abs_le.1 he
  have htop : top n R θ ≤ 1 / 2 - 2 * width n R θ := by
    unfold top
    linarith
  have key : spineY n R θ e τ ∈ Icc e (e + top n R θ) := by
    have hmul : ∀ c ∈ Icc (0 : ℝ) 1, top n R θ * c ∈ Icc 0 (top n R θ) := fun c hc =>
      ⟨mul_nonneg (by linarith [hT.1]) hc.1, mul_le_of_le_one_right (by linarith [hT.1]) hc.2⟩
    rcases spine_cases (e := e) hτ with ⟨-, q, -⟩ | ⟨q', q, -⟩ | ⟨-, q, -⟩ | ⟨q', q, -⟩ |
      ⟨-, q, -⟩ <;> rw [q]
    pick_goal 2
    · obtain ⟨u, v⟩ := hmul (5 * τ - 1) ⟨by linarith [q'.1], by linarith [q'.2]⟩
      constructor <;> linarith
    pick_goal 3
    · obtain ⟨u, v⟩ := hmul (4 - 5 * τ) ⟨by linarith [q'.2], by linarith [q'.1]⟩
      constructor <;> linarith
    all_goals constructor <;> linarith [hT.1]
  exact ⟨key, by linarith [key.2], by linarith [key.1]⟩

/-- The distance of the two sides at these heights. -/
theorem gap_mem :
    nearT n R θ (spineY n R θ e τ) - farT n R θ (spineY n R θ e τ) ∈
      Icc (width n R θ) (5 * width n R θ) := by
  obtain ⟨⟨a, b⟩, -, -⟩ := h.spineY_mem he hτ
  obtain ⟨e0, e1⟩ := abs_le.1 he
  have hl := h.lean_lt_one
  have hl0 := h.lean_pos
  have hlt := h.lean_mul_top
  unfold nearT farT
  constructor <;> nlinarith [h.margins.1]

/-- Relative to the shear a parallel is between the last crossing and the extra point. -/
theorem spine_sub_turned_mem :
    (spine n R θ e τ).1 - turned (spineY n R θ e τ) ∈ Icc (θ n) 1 ∧
      (0 < τ → θ n < (spine n R θ e τ).1 - turned (spineY n R θ e τ)) ∧
      (τ < 1 → (spine n R θ e τ).1 - turned (spineY n R θ e τ) < 1) ∧
      (τ ∈ Icc (1 / 5) (4 / 5) →
        (spine n R θ e τ).1 - turned (spineY n R θ e τ) ≤ root n θ + 4 * width n R θ) := by
  obtain ⟨hw, h1, h2, -⟩ := h.margins
  obtain ⟨hY, hY2, hY0⟩ := h.spineY_mem he hτ
  obtain ⟨g0, g1⟩ := h.gap_mem he hτ
  obtain ⟨e0, e1⟩ := abs_le.1 he
  have hl := h.lean_lt_one
  have hl0 := h.lean_pos
  have hlt := h.lean_mul_top
  have hw1 : width n R θ ≤ 1 / 16 := by linarith [h.margins.2.2.2.2.2.2.1]
  have hle : |lean n R θ * e| ≤ width n R θ / 4 := by
    rw [abs_mul, abs_of_pos hl0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl.le).trans he
  obtain ⟨l0, l1⟩ := abs_le.1 hle
  set Y := spineY n R θ e τ
  have hlY : lean n R θ * Y ∈ Icc (-(width n R θ / 4)) (5 / 4 * width n R θ) := by
    have u := mul_le_mul_of_nonneg_left hY.1 hl0.le
    have v := mul_le_mul_of_nonneg_left hY.2 hl0.le
    rw [mul_add] at v
    constructor <;> linarith
  obtain ⟨y0, y1⟩ := hlY
  set G := nearT n R θ Y - farT n R θ Y with hG
  have heG : |e * G| ≤ 5 / 4 * width n R θ := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ G by linarith)]
    calc |e| * G ≤ (1 / 4) * (5 * width n R θ) :=
          mul_le_mul (by linarith) g1 (by linarith) (by norm_num)
      _ = _ := by ring
  obtain ⟨G0, G1⟩ := abs_le.1 heG
  have hF : farT n R θ Y - e * G - turned Y ∈
      Icc (θ n + 4 * width n R θ) (root n θ + width n R θ) := by
    unfold farT
    constructor <;> linarith
  have hN : nearT n R θ Y + e * G - turned Y ∈
      Icc (θ n + 4 * width n R θ) (root n θ + 4 * width n R θ) := by
    unfold nearT
    constructor <;> linarith
  have hsame : (τ ≤ 1 / 5 ∨ 4 / 5 ≤ τ) → Y = e → turned Y = 0 := fun _ q => by
    rw [q]
    exact turned_of_le (by linarith)
  rcases spine_cases (e := e) hτ with ⟨q, qY, qT⟩ | ⟨q, -, qT⟩ | ⟨q, -, qT⟩ | ⟨q, -, qT⟩ |
    ⟨q, qY, qT⟩
  · have hρ := hsame (.inl q) qY
    rw [qT, hρ, sub_zero]
    rw [hρ, sub_zero] at hF
    have hcomb : ∀ c ∈ Icc (0 : ℝ) 1, (1 - c) * θ n + c * (farT n R θ Y - e * G) =
        θ n + c * (farT n R θ Y - e * G - θ n) := fun c _ => by ring
    rw [hcomb (5 * τ) ⟨by linarith [hτ.1], by linarith⟩]
    have hp : 0 ≤ farT n R θ Y - e * G - θ n := by linarith [hF.1]
    have hq : 5 * τ * (farT n R θ Y - e * G - θ n) ≤ farT n R θ Y - e * G - θ n :=
      mul_le_of_le_one_left hp (by linarith)
    refine ⟨⟨le_add_of_nonneg_right (mul_nonneg (by linarith [hτ.1]) hp), ?_⟩,
      fun p => lt_add_of_pos_right _ (mul_pos (by linarith) (by linarith [hF.1])),
      fun _ => ?_, fun _ => ?_⟩ <;> linarith [hF.2]
  · rw [qT]
    exact ⟨⟨by linarith [hF.1], by linarith [hF.2]⟩, fun _ => by linarith [hF.1],
      fun _ => by linarith [hF.2], fun _ => by linarith [hF.2]⟩
  · have hc : ∀ σ ∈ Icc (0 : ℝ) 1, farT n R θ Y + ((1 + 2 * e) * σ - e) * G - turned Y ∈
        Icc (θ n + 4 * width n R θ) (root n θ + 4 * width n R θ) := fun σ hσ => by
      have eq : farT n R θ Y + ((1 + 2 * e) * σ - e) * G - turned Y =
          (1 - σ) * (farT n R θ Y - e * G - turned Y) +
            σ * (nearT n R θ Y + e * G - turned Y) := by
        rw [hG]
        ring
      rw [eq]
      exact convex_Icc _ _ ⟨hF.1, by linarith [hF.2]⟩ hN (by linarith [hσ.2]) hσ.1
        (sub_add_cancel 1 σ)
    obtain ⟨c0, c1⟩ := hc (5 * τ - 2) ⟨by linarith [q.1], by linarith [q.2]⟩
    rw [qT]
    exact ⟨⟨by linarith, by linarith⟩, fun _ => by linarith, fun _ => by linarith, fun _ => c1⟩
  · rw [qT]
    exact ⟨⟨by linarith [hN.1], by linarith [hN.2]⟩, fun _ => by linarith [hN.1],
      fun _ => by linarith [hN.2], fun _ => by linarith [hN.2]⟩
  · have hρ := hsame (.inr q) qY
    rw [qT, hρ, sub_zero]
    rw [hρ, sub_zero] at hN
    have hcomb : (5 - 5 * τ) * (nearT n R θ Y + e * G) + (5 * τ - 4) =
        1 - (5 - 5 * τ) * (1 - (nearT n R θ Y + e * G)) := by ring
    rw [hcomb]
    have hp : 0 < 1 - (nearT n R θ Y + e * G) := by linarith [hN.2]
    have hq : (5 - 5 * τ) * (1 - (nearT n R θ Y + e * G)) ≤ 1 - (nearT n R θ Y + e * G) :=
      mul_le_of_le_one_left hp.le (by linarith)
    refine ⟨⟨?_, sub_le_self _ (mul_nonneg (by linarith [hτ.2]) hp.le)⟩, fun _ => ?_,
      fun p => sub_lt_self _ (mul_pos (by linarith) hp), fun p => ?_⟩
    · linarith [hN.1]
    · linarith [hN.1]
    · obtain rfl : τ = 4 / 5 := le_antisymm p.2 q
      linarith [hN.2]

/-- A parallel does not get beyond the tip. -/
theorem spine_lt_tip : (spine n R θ e τ).1 < 1 + θ (R + 1) := by
  obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
  obtain ⟨hY, -, -⟩ := h.spineY_mem he hτ
  obtain ⟨-, -, -, hm⟩ := h.spine_sub_turned_mem he hτ
  obtain ⟨e0, e1⟩ := abs_le.1 he
  by_cases q : τ ∈ Icc (1 / 5) (4 / 5)
  · have := hm q
    have hρ : turned (spineY n R θ e τ) ≤ turned (top n R θ) + 4 * (width n R θ / 4) :=
      (monotone_turned
        (show spineY n R θ e τ ≤ top n R θ + width n R θ / 4 by linarith [hY.2])).trans
        (turned_add_le _ (by linarith))
    rw [turned_of_mem ⟨h.top_mem.1.le, h.top_mem.2.le⟩, top] at hρ
    linarith
  · have hρ : turned (spineY n R θ e τ) = 0 := by
      refine turned_of_le ?_
      rcases spine_cases (e := e) hτ with ⟨-, r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩ | ⟨r, -⟩ | ⟨-, r, -⟩
      · rw [r]; linarith
      · exact absurd ⟨r.1, by linarith [r.2]⟩ q
      · exact absurd ⟨by linarith [r.1], by linarith [r.2]⟩ q
      · exact absurd ⟨by linarith [r.1], r.2⟩ q
      · rw [r]; linarith
    linarith [(h.spine_sub_turned_mem he hτ).1.2]

/-- A parallel is off the new curves unless it is the spine. -/
theorem spine_free (hne : e ≠ 0) (h0 : 0 < τ) (h1 : τ < 1)
    (hf : spine n R θ e τ ∉ fibres n θ) : spine n R θ e τ ∈ free n R θ := by
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  obtain ⟨-, a, b, -⟩ := h.spine_sub_turned_mem he hτ
  have a := a h0
  have b := b h1
  obtain ⟨hY, hY2, hY0⟩ := h.spineY_mem he hτ
  obtain ⟨g0, g1⟩ := h.gap_mem he hτ
  obtain ⟨e0, e1⟩ := abs_le.1 he
  have hT := h.top_mem
  refine ⟨?_, hf⟩
  set Y := spineY n R θ e τ with hYd
  set T := (spine n R θ e τ).1 with hTd
  rw [show spine n R θ e τ = (T, Y) from rfl]
  have hY4 : Y ≤ 0 → turned Y = 0 := fun q => turned_of_le (by linarith)
  have hground : Y < 0 → (T, Y) ∉ lowerCurves n R θ := fun q hl => by
    rw [h.mem_lowerCurves_of_outside (.inl q)] at hl
    obtain ⟨i, hi⟩ := hl
    rw [hY4 q.le] at a b
    have a1 : (-1 : ℝ) < i := by linarith
    have a2 : (i : ℝ) < 0 := by linarith
    norm_cast at a1 a2
    omega
  rcases lt_or_gt_of_ne hne with q | q
  · rcases lt_or_ge Y 0 with r | r
    · exact hground r
    have key : farT n R θ Y < T ∧ T < nearT n R θ Y ∧ Y < top n R θ := by
      rcases spine_cases (e := e) hτ with ⟨-, s, -⟩ | ⟨-, sY, sT⟩ | ⟨p, sY, sT⟩ | ⟨-, sY, sT⟩ |
        ⟨-, s, -⟩
      · linarith
      · rw [← hYd, ← hTd] at sT
        exact ⟨by nlinarith, by nlinarith, by nlinarith [hY.2]⟩
      · rw [← hYd, ← hTd] at sT
        refine ⟨?_, ?_, by linarith [hY.2]⟩
        · nlinarith [mul_pos (show 0 < (1 + 2 * e) * (5 * τ - 2) - e by
            nlinarith [p.1]) (show 0 < nearT n R θ Y - farT n R θ Y by linarith)]
        · nlinarith [mul_pos (show 0 < 1 - ((1 + 2 * e) * (5 * τ - 2) - e) by
            nlinarith [p.2]) (show 0 < nearT n R θ Y - farT n R θ Y by linarith)]
      · rw [← hYd, ← hTd] at sT
        exact ⟨by nlinarith, by nlinarith, by nlinarith [hY.2]⟩
      · linarith
    obtain ⟨k1, k2, k3⟩ := key
    rcases r.lt_or_eq with r | r
    · have hwin : (T, Y) ∈ window := ⟨r, show turned Y < T by linarith [h.mem_Icc (Nat.le_succ n)],
        show T < 1 + turned Y by linarith⟩
      exact fun hl => IsKnots.notMem_raisedFinger_inside k3 k1 k2
        ((h.mem_lowerCurves_window hwin).1 hl)
    · rw [← r] at k1 k2 a b ⊢
      rw [turned_of_le (by norm_num), sub_zero] at a b
      refine (h.baseParts_spec (.inl rfl) (p := (T, 0)) ⟨⟨by norm_num, lt_min ?_ ?_⟩,
        k1, lt_min k2 ?_⟩).2.2.1 <;> simp only [Prod.swap_prod_mk]
      · linarith [(h.farH_mem h.theta_one_mem).1]
      · linarith [hT.1]
      · linarith [h.apply_one_pos]
  · have hpos : 0 < Y := by linarith [hY.1]
    have hwin : (T, Y) ∈ window := ⟨hpos, show turned Y < T by linarith,
      show T < 1 + turned Y by linarith⟩
    refine fun hl => h.notMem_raisedFinger ?_ ((h.mem_lowerCurves_window hwin).1 hl)
    rcases spine_cases (e := e) hτ with ⟨p, sY, sT⟩ | ⟨-, -, sT⟩ | ⟨-, sY, -⟩ | ⟨-, -, sT⟩ |
      ⟨p, sY, sT⟩
    · rw [← hYd, ← hTd] at sT
      rw [← hYd] at sY
      refine .inr (.inl ?_)
      have hfn := (h.lt_farT hpos.le).2
      rw [sT]
      nlinarith [mul_pos q (show 0 < nearT n R θ Y - farT n R θ Y by linarith)]
    · rw [← hYd, ← hTd] at sT
      exact .inr (.inl (by nlinarith))
    · rw [← hYd] at sY
      exact .inl (by linarith)
    · rw [← hYd, ← hTd] at sT
      exact .inr (.inr (by nlinarith))
    · rw [← hYd, ← hTd] at sT
      rw [← hYd] at sY
      refine .inr (.inr ?_)
      have hn := h.nearT_lt hpos.le
      rw [turned_of_le (by linarith : Y ≤ 1 / 4), add_zero] at hn
      rw [sT]
      nlinarith [mul_pos q (show 0 < nearT n R θ Y - farT n R θ Y by linarith)]

omit he in
/-- The spine is on the new curves. -/
theorem spine_zero_mem : spine n R θ 0 τ ∈ lowerCurves n R θ := by
  obtain ⟨hw, m1, m2, -, -, -, m6, -⟩ := h.margins
  have he : |(0 : ℝ)| ≤ width n R θ / 4 := by
    rw [abs_zero]
    linarith
  obtain ⟨⟨a, b⟩, -⟩ := h.spine_sub_turned_mem he hτ
  obtain ⟨hY, -, -⟩ := h.spineY_mem he hτ
  rw [zero_add] at hY
  have hT := h.top_mem
  set Y := spineY n R θ 0 τ with hYd
  set T := (spine n R θ 0 τ).1 with hTd
  rw [show spine n R θ 0 τ = (T, Y) from rfl]
  rcases spine_cases (e := 0) hτ with ⟨p, sY, sT⟩ | ⟨-, -, sT⟩ | ⟨p, sY, sT⟩ | ⟨-, -, sT⟩ |
    ⟨p, sY, sT⟩
  all_goals
    rw [← hYd, ← hTd] at sT
    simp only [zero_mul, sub_zero, add_zero, mul_zero, one_mul] at sT
  · rw [← hYd] at sY
    refine ⟨1, .inl ⟨sY, ?_, ?_⟩⟩ <;> simp only [Int.cast_one] <;>
      rw [sT, sY, farT, turned_of_le (by norm_num)] <;> nlinarith [hτ.1]
  · exact ⟨0, .inr (.inr (.inl ⟨hY.1, hY.2, .inl (by simpa using sT)⟩))⟩
  · rw [← hYd, zero_add] at sY
    have := h.farT_lt_nearT (le_refl (top n R θ))
    refine ⟨0, .inr (.inr (.inr ⟨sY, ?_, ?_⟩))⟩ <;>
      simp only [Int.cast_zero, add_zero] <;> rw [sT, sY] <;> nlinarith [p.1, p.2]
  · exact ⟨0, .inr (.inr (.inl ⟨hY.1, hY.2, .inr (by simpa using sT)⟩))⟩
  · rw [← hYd] at sY
    refine ⟨0, .inl ⟨sY, ?_, ?_⟩⟩ <;> simp only [Int.cast_zero, add_zero] <;>
      rw [sT, sY, nearT, turned_of_le (by norm_num)] <;> nlinarith [hτ.2]

end IsKnots

end FloerTheory.BorderedUniqueness.FingerDrawing

end
