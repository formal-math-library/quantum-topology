/-
The phase of the turns as a function of the height.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.AnnularTwist
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.Window

/-!
# The phase of the turns in the window

A height is a number of periods.  The phase makes the turns of the window inside the window of
each period, gaining `N` there, and rests outside it.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.windowPhase`: the phase.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.isPhase_windowPhase`: it is a phase gaining `N`.
* `FloerLinks.GrigsbyNi.Twisting.exists_windowPhase_arctan`: over a direction of negative slope
  it is the number of turns in the plane of that slope, up to whole turns.
* `FloerLinks.GrigsbyNi.Twisting.windowPhase_eq_int`: outside the window it is whole.
-/

open Braid Set Real
open scoped ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m : ℕ}

/-- The phase of the turns in the window at the height `h`, counted in periods. -/
def windowPhase (w : List (Fin (m - 1) × Bool)) (N : ℤ) (h : ℝ) : ℝ :=
  N * (⌊h⌋ + smoothTransition (windowDepth w * Int.fract h - windowStart w))

/-- The window lies in the last half of the period. -/
theorem windowDepth_bounds (w : List (Fin (m - 1) × Bool)) :
    0 < windowDepth w ∧ windowDepth w / 2 < windowStart w ∧
      windowStart w + 1 < windowDepth w := by
  have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  unfold windowDepth windowStart
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The phase gains `N` in one period and is smooth.** -/
theorem isPhase_windowPhase (w : List (Fin (m - 1) × Bool)) (N : ℤ) :
    IsPhase N (windowPhase w N) where
  add_one h := by
    simp only [windowPhase, Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]
    ring
  contDiff := by
    obtain ⟨hD, h1, h2⟩ := windowDepth_bounds w
    refine contDiff_iff_contDiffAt.2 fun h => ?_
    set k := ⌊h⌋ with hk
    have hlo : (k : ℝ) ≤ h := Int.floor_le h
    have hhi : h < k + 1 := Int.lt_floor_add_one h
    rcases hlo.eq_or_lt with he | hlt
    · -- at a whole height the phase is constant nearby
      refine (contDiffAt_const (c := (N : ℝ) * k)).congr_of_eventuallyEq ?_
      set ε := min (windowStart w) (windowDepth w - windowStart w - 1) / windowDepth w with hε
      have hε0 : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) hD
      have hεS : windowDepth w * ε ≤ windowStart w := by
        rw [hε, mul_div_cancel₀ _ hD.ne']
        exact min_le_left _ _
      have hεD : windowDepth w * ε ≤ windowDepth w - windowStart w - 1 := by
        rw [hε, mul_div_cancel₀ _ hD.ne']
        exact min_le_right _ _
      have hε1 : ε < 1 := by
        by_contra hle
        nlinarith [not_lt.1 hle]
      filter_upwards [Ioo_mem_nhds (show h - ε < h by linarith) (show h < h + ε by linarith)]
        with x hx
      rcases lt_or_ge x h with hxh | hxh
      · have hfl : ⌊x⌋ = k - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
        rw [windowPhase, Int.fract, hfl, smoothTransition.one_of_one_le]
        · push_cast; ring
        · push_cast
          nlinarith [mul_lt_mul_of_pos_left hx.1 hD]
      · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hx.2]⟩
        rw [windowPhase, Int.fract, hfl, smoothTransition.zero_of_nonpos, add_zero]
        nlinarith [mul_lt_mul_of_pos_left hx.2 hD]
    · refine ((contDiff_const (c := (N : ℝ))).mul ((contDiff_const (c := (k : ℝ))).add
        (smoothTransition.contDiff.comp (((contDiff_const (c := windowDepth w)).mul
          (contDiff_id.sub (contDiff_const (c := (k : ℝ))))).sub
            (contDiff_const (c := windowStart w)))))).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hlt hhi] with x hx
      have hfl : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩
      simp [windowPhase, Int.fract, hfl]

/-- **Over a direction of negative slope the phase is the number of turns, up to whole turns.** -/
theorem exists_windowPhase_arctan (w : List (Fin (m - 1) × Bool)) (N : ℤ) {s : ℝ} (hs : s < 0) :
    ∃ j : ℤ, windowPhase w N (arctan s / (2 * π)) = slopeTurns w N s + j := by
  refine ⟨-N, ?_⟩
  have h1 : arctan s < 0 := arctan_zero ▸ arctan_strictMono hs
  have h2 := neg_pi_div_two_lt_arctan s
  have hfl : ⌊arctan s / (2 * π)⌋ = -1 := by
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ two_pi_pos]
      linarith [pi_pos]
    · rw [Int.cast_neg, Int.cast_one, div_lt_iff₀ two_pi_pos]
      linarith
  have hfr : Int.fract (arctan s / (2 * π)) = (2 * π + arctan s) / (2 * π) := by
    rw [Int.fract, hfl]
    field_simp
    push_cast
    ring
  rw [windowPhase, hfl, hfr, slopeTurns, windowTurns]
  push_cast
  ring

/-- **Outside the window of the period the phase is whole.** -/
theorem windowPhase_eq_int (w : List (Fin (m - 1) × Bool)) (N : ℤ) {h : ℝ}
    (hh : Int.fract h ∉ Ioo (windowStart w / windowDepth w)
      ((windowStart w + 1) / windowDepth w)) :
    ∃ j : ℤ, windowPhase w N h = j := by
  obtain ⟨hD, -, -⟩ := windowDepth_bounds w
  rw [mem_Ioo, not_and_or, not_lt, not_lt, le_div_iff₀ hD, div_le_iff₀ hD, mul_comm] at hh
  rcases hh with hh | hh
  · refine ⟨N * ⌊h⌋, ?_⟩
    rw [windowPhase, smoothTransition.zero_of_nonpos (by linarith)]
    push_cast
    ring
  · refine ⟨N * (⌊h⌋ + 1), ?_⟩
    rw [windowPhase, smoothTransition.one_of_one_le (by linarith)]
    push_cast
    ring

end FloerLinks.GrigsbyNi.Twisting
