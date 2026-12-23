/-
Straightened strands and turned points in the window of the turns.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.TurnPatch
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowPath
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The window of the turns

In the last quarter of a turn the strands of the word rest.  Straightened there, the outer slot
`p` runs along the line `x = m - p` of the level `z = 0`.  The planes through the line `x = μ a`,
`y = 0` parallel to the vertical axis, with `a` between the outer and the inner slots, cut these
lines; the outer points are turned in them about their middle by a number of turns that depends
on the slope of the plane.  For `μ = 0` the planes are half-planes through the axis.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.straighten`: the factor that straightens the strands.
* `FloerLinks.GrigsbyNi.Twisting.windowPoint`, `windowShift`: the turned points.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.contDiff_windowShift`: the shift is smooth.
* `FloerLinks.GrigsbyNi.Twisting.slopeTurns_eq_of_notMem`: whole turns outside the window.
-/

open Braid Set Real
open scoped ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m : ℕ}

/-- The line between the outer and the inner slots. -/
def pushLine (m n : ℕ) : ℝ := (m : ℝ) - n + 1 / 2

/-- The middle of the outer slots, as a radius. -/
def centreRadius (m n : ℕ) : ℝ := (m : ℝ) - ((n : ℝ) - 1) / 2

/-- The beginning of the window, as an angle before the end of the turn. -/
def windowLo (w : List (Fin (m - 1) × Bool)) : ℝ :=
  2 * π * (windowStart w / windowDepth w) - 2 * π

/-- The end of the window, as an angle before the end of the turn. -/
def windowHi (w : List (Fin (m - 1) × Bool)) : ℝ :=
  2 * π * ((windowStart w + 1) / windowDepth w) - 2 * π

/-- The angle from which on no turned point is moved. -/
def windowEnd (w : List (Fin (m - 1) × Bool)) : ℝ := arctan (tan (windowHi w) / (4 * m))

/-- The number of turns in the plane of slope `s`. -/
def slopeTurns (w : List (Fin (m - 1) × Bool)) (N : ℤ) (s : ℝ) : ℝ :=
  windowTurns w N (windowDepth w * ((2 * π + arctan s) / (2 * π)))

/-- The angles of the window. -/
theorem window_bounds (w : List (Fin (m - 1) × Bool)) :
    -(π / 2) < windowLo w ∧ windowLo w < windowHi w ∧ windowHi w < 0 ∧ -(π / 4) < windowHi w := by
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hπ := pi_pos
  unfold windowLo windowHi windowDepth windowStart
  set T : ℝ := 4 * w.length + 7 with hT
  have hT7 : 7 ≤ T := by rw [hT]; linarith
  have h0 : 0 < T + 2 := by linarith
  have e1 : 2 * π * (T / (T + 2)) - 2 * π = -(4 * π / (T + 2)) := by field_simp; ring
  have e2 : 2 * π * ((T + 1) / (T + 2)) - 2 * π = -(2 * π / (T + 2)) := by field_simp; ring
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [neg_lt_neg_iff, div_lt_iff₀ h0]; nlinarith
  · rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right h0]; linarith
  · rw [neg_lt_zero]; positivity
  · rw [neg_lt_neg_iff, div_lt_iff₀ h0]; nlinarith

/-- The slope of the end of the window. -/
theorem tan_windowHi (w : List (Fin (m - 1) × Bool)) :
    -1 < tan (windowHi w) ∧ tan (windowHi w) < 0 := by
  obtain ⟨-, -, h3, h4⟩ := window_bounds w
  refine ⟨?_, tan_neg_of_neg_of_pi_div_two_lt h3 (by linarith [pi_pos])⟩
  have := tan_lt_tan_of_lt_of_lt_pi_div_two (x := -(π / 4)) (y := windowHi w)
    (by linarith [pi_pos]) (by linarith [pi_pos]) h4
  rwa [tan_neg, tan_pi_div_four] at this

/-- The last angle of the window is after its end and before the end of the turn. -/
theorem windowEnd_bounds (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    windowHi w ≤ windowEnd w ∧ windowEnd w < 0 ∧
      tan (windowEnd w) = tan (windowHi w) / (4 * m) := by
  obtain ⟨h1, h2⟩ := tan_windowHi w
  obtain ⟨hlo, hlh, h3, -⟩ := window_bounds w
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_, tan_arctan _⟩
  · rw [← arctan_tan (x := windowHi w) (by linarith) (by linarith [pi_pos]), windowEnd]
    refine arctan_mono ?_
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [windowEnd, ← arctan_zero]
    exact arctan_strictMono (div_neg_of_neg_of_pos h2 (by positivity))

/-- Outside the window of slopes the turns are whole. -/
theorem slopeTurns_eq_of_notMem (w : List (Fin (m - 1) × Bool)) (N : ℤ) {s : ℝ}
    (h : s ≤ tan (windowLo w) ∨ tan (windowHi w) ≤ s) : ∃ j : ℤ, slopeTurns w N s = j := by
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hD : 0 < windowDepth w := by unfold windowDepth windowStart; linarith
  have key : windowDepth w * ((2 * π + arctan s) / (2 * π)) =
      windowStart w + windowDepth w * (arctan s - windowLo w) / (2 * π) := by
    unfold windowLo
    field_simp
    ring
  rcases h with h | h
  · refine ⟨0, ?_⟩
    have h1 : arctan s ≤ windowLo w := by
      have := arctan_mono h
      rwa [arctan_tan hlo (by linarith [pi_pos])] at this
    have h2 : windowDepth w * (arctan s - windowLo w) / (2 * π) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith))
        two_pi_pos.le
    rw [slopeTurns, windowTurns, key, smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · refine ⟨N, ?_⟩
    have h1 : windowHi w ≤ arctan s := by
      have := arctan_mono h
      rwa [arctan_tan (by linarith) (by linarith [pi_pos])] at this
    have h2 : 1 ≤ windowDepth w * (arctan s - windowLo w) / (2 * π) := by
      rw [le_div_iff₀ two_pi_pos]
      have e : windowDepth w * (windowHi w - windowLo w) = 2 * π := by
        unfold windowHi windowLo
        field_simp
        ring
      nlinarith
    rw [slopeTurns, windowTurns, key, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The angle from which on the strands are straight. -/
def straightLo (w : List (Fin (m - 1) × Bool)) : ℝ := (windowLo w - π / 2) / 2

/-- The angle up to which the strands are straight. -/
def straightHi (w : List (Fin (m - 1) × Bool)) : ℝ := windowEnd w / 2

/-- The bump that straightens, at an angle before the end of the turn. -/
def straightBump (w : List (Fin (m - 1) × Bool)) (φ : ℝ) : ℝ :=
  step ((straightLo w - π / 2) / 2) (straightLo w) φ *
    (1 - step (straightHi w) (straightHi w / 2) φ)

/-- The factor that straightens, less one. -/
def straightExcess (w : List (Fin (m - 1) × Bool)) (φ : ℝ) : ℝ :=
  (1 - straightBump w φ * (1 - cos φ))⁻¹ - 1

/-- **The factor that straightens the strands in the window.** -/
def straighten (w : List (Fin (m - 1) × Bool)) (π' : Equiv.Perm (Fin m)) (k : Fin m) (θ : ℝ) : ℝ :=
  1 + turnPatch π' (fun _ => straightExcess w) k θ

/-- The slope in the plane through the line `x = μ a` of the point of the line `x = r` at the angle
`φ`. -/
def windowSlope (a μ r φ : ℝ) : ℝ := r * tan φ / (r - μ * a)

/-- The radius coordinate of the slot `p` turned by `s` turns. -/
def turnedRadius (n : ℕ) (p : Fin m) (s : ℝ) : ℝ :=
  centreRadius m n + ((m : ℝ) - p.val - centreRadius m n) * cos (2 * π * s)

/-- The height of the slot `p` turned by `s` turns. -/
def turnedHeight (n : ℕ) (p : Fin m) (s : ℝ) : ℝ :=
  -(((m : ℝ) - p.val - centreRadius m n) * sin (2 * π * s))

/-- **The turned point of the slot `p` at the angle `φ`.** -/
def windowPoint (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (μ : ℝ) (p : Fin m) (φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ
  !₂[turnedRadius n p (slopeTurns w N s),
    s * (turnedRadius n p (slopeTurns w N s) - μ * pushLine m n),
    turnedHeight n p (slopeTurns w N s)]

/-- The point of the straightened slot `p` at the angle `φ`. -/
def linePoint (p : Fin m) (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(m : ℝ) - p.val, ((m : ℝ) - p.val) * tan φ, 0]

/-- **The shift from the straightened strands to the turned points.** -/
def windowShift (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (μ : ℝ) (p : Fin m) (φ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if p.val < n ∧ φ ∈ Ioo (-(π / 2)) 0 then windowPoint w n N μ p φ - linePoint p φ else 0

/-- Outer slots lie a half or more beyond the line. -/
theorem half_le_sub {n : ℕ} {p : Fin m} (hp : p.val < n) {μ : ℝ} (hμ : μ ∈ Icc (0 : ℝ) 1)
    (hn : n ≤ m) :
    1 / 2 ≤ (m : ℝ) - p.val - μ * pushLine m n := by
  have h1 : (p.val : ℝ) + 1 ≤ n := by exact_mod_cast hp
  have h2 : (n : ℝ) ≤ m := by exact_mod_cast hn
  have h3 : 0 ≤ pushLine m n := by unfold pushLine; linarith
  have h4 : μ * pushLine m n ≤ pushLine m n := mul_le_of_le_one_left h3 hμ.2
  unfold pushLine at h4 ⊢
  linarith

/-- Turned outer slots stay among the outer slots. -/
theorem turnedRadius_mem {n : ℕ} {p : Fin m} (hp : p.val < n) (s : ℝ) :
    turnedRadius n p s ∈ Icc ((m : ℝ) - n + 1) m := by
  have h1 : (p.val : ℝ) + 1 ≤ n := by exact_mod_cast hp
  have h0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
  have hc := abs_le.1 (abs_cos_le_one (2 * π * s))
  unfold turnedRadius centreRadius
  constructor <;>
  · rcases le_total ((p.val : ℝ) - ((n : ℝ) - 1) / 2) 0 with h | h <;> nlinarith

/-- Whole turns leave the slot. -/
theorem turned_int {n : ℕ} (p : Fin m) (j : ℤ) :
    turnedRadius n p j = (m : ℝ) - p.val ∧ turnedHeight n p j = 0 := by
  have h : 2 * π * (j : ℝ) = j * (2 * π) := by ring
  have hs : sin ((j : ℝ) * (2 * π)) = 0 := by simpa using sin_add_int_mul_two_pi 0 j
  simp [turnedRadius, turnedHeight, h, cos_int_mul_two_pi, hs]

/-- With whole turns nothing moves. -/
theorem windowPoint_eq_line {w : List (Fin (m - 1) × Bool)} {n : ℕ} {N : ℤ} {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hn : n ≤ m) {p : Fin m} (hp : p.val < n) {φ : ℝ} {j : ℤ}
    (hj : slopeTurns w N (windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ) = j) :
    windowPoint w n N μ p φ = linePoint p φ := by
  have h := half_le_sub hp hμ hn
  simp only [windowPoint, linePoint, hj, (turned_int p j).1, (turned_int p j).2]
  ext i
  fin_cases i <;> simp [windowSlope]
  field_simp

/-- The slope compared with the tangent of the angle. -/
theorem windowSlope_bounds {n : ℕ} {p : Fin m} (hp : p.val < n) (hn : n ≤ m) {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) {φ : ℝ} (hφ : tan φ ≤ 0) :
    4 * m * tan φ ≤ windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ ∧
      windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ ≤ tan φ := by
  have h := half_le_sub hp hμ hn
  have ha : 0 ≤ μ * pushLine m n := by
    have h2 : (n : ℝ) ≤ m := by exact_mod_cast hn
    exact mul_nonneg hμ.1 (by unfold pushLine; linarith)
  have h0 : (0 : ℝ) ≤ p.val := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  unfold windowSlope
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hm (show 0 ≤ (m : ℝ) - p.val - μ * pushLine m n - 1 / 2 by linarith),
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * (m : ℝ) * ((m : ℝ) - p.val - μ * pushLine m n) -
        ((m : ℝ) - p.val) by nlinarith) hφ]
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- Away from the window of angles nothing moves. -/
theorem windowShift_eq_zero {w : List (Fin (m - 1) × Bool)} {n : ℕ} {N : ℤ} {μ : ℝ}
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hn : n ≤ m) {p : Fin m} {φ : ℝ}
    (hφ : φ ≤ windowLo w ∨ windowEnd w ≤ φ) : windowShift w n N μ p φ = 0 := by
  unfold windowShift
  split
  · next h =>
    obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
    have hm : 0 < m := lt_of_lt_of_le (Nat.zero_lt_of_lt h.1) hn
    obtain ⟨he1, he2, he3⟩ := windowEnd_bounds hm w
    have htan : tan φ ≤ 0 := (tan_neg_of_neg_of_pi_div_two_lt h.2.2 h.2.1).le
    obtain ⟨hl, hu⟩ := windowSlope_bounds h.1 hn hμ htan
    have hmono : ∀ {x y : ℝ}, -(π / 2) < x → y < π / 2 → x ≤ y → tan x ≤ tan y := by
      intro x y hx hy hxy
      rcases hxy.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (tan_lt_tan_of_lt_of_lt_pi_div_two hx hy hlt).le
    have hout : windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ ≤ tan (windowLo w) ∨
        tan (windowHi w) ≤ windowSlope (pushLine m n) μ ((m : ℝ) - p.val) φ := by
      rcases hφ with hφ | hφ
      · exact Or.inl (hu.trans (hmono h.2.1 (by linarith [pi_pos]) hφ))
      · refine Or.inr (le_trans ?_ hl)
        have := hmono (by linarith) (by linarith [h.2.2, pi_pos]) hφ
        rw [he3, div_le_iff₀ (by positivity)] at this
        linarith
    obtain ⟨j, hj⟩ := slopeTurns_eq_of_notMem w N hout
    rw [windowPoint_eq_line hμ hn h.1 hj, sub_self]
  · rfl

/-- **The shift is smooth.** -/
theorem contDiff_windowShift {w : List (Fin (m - 1) × Bool)} {n : ℕ} (hn : n ≤ m) (N : ℤ)
    (p : Fin m) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => windowShift w n N (smoothTransition y.1) p y.2 := by
  have hμ : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hp : p.val < n
  swap
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
    filter_upwards with z
    simp [windowShift, hp]
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  have hm : 0 < m := lt_of_lt_of_le (Nat.zero_lt_of_lt hp) hn
  obtain ⟨he1, he2, -⟩ := windowEnd_bounds hm w
  by_cases hy : y.2 ∈ Ioo (-(π / 2)) 0
  swap
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
    rcases hy with hy | hy
    · filter_upwards [continuous_snd.continuousAt.eventually
        (Iio_mem_nhds (show y.2 < windowLo w by linarith))] with z hz
      exact windowShift_eq_zero (hμ _) hn (Or.inl (le_of_lt hz))
    · filter_upwards [continuous_snd.continuousAt.eventually
        (Ioi_mem_nhds (show windowEnd w < y.2 by linarith))] with z hz
      exact windowShift_eq_zero (hμ _) hn (Or.inr (le_of_lt hz))
  have hcos : cos y.2 ≠ 0 := (cos_pos_of_mem_Ioo ⟨hy.1, by linarith [hy.2, pi_pos]⟩).ne'
  have hden := half_le_sub hp (hμ y.1) hn
  have hst : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothTransition z.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have htan : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => tan z.2) y :=
    (contDiffAt_tan.2 hcos).comp y contDiffAt_snd
  have hs : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => windowSlope (pushLine m n) (smoothTransition z.1)
      ((m : ℝ) - p.val) z.2) y :=
    (contDiffAt_const.mul htan).div (contDiff_const.sub (hst.mul contDiff_const)).contDiffAt
      (by linarith)
  have hturn : ContDiff ℝ ∞ (slopeTurns w N) := by
    unfold slopeTurns windowTurns
    exact contDiff_const.mul (smoothTransition.contDiff.comp ((contDiff_const.mul
      ((contDiff_const.add contDiff_arctan).div_const _)).sub contDiff_const))
  have hT := hturn.contDiffAt.comp y hs
  have hX : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => turnedRadius n p (slopeTurns w N
      (windowSlope (pushLine m n) (smoothTransition z.1) ((m : ℝ) - p.val) z.2))) y :=
    contDiffAt_const.add (contDiffAt_const.mul
      (contDiff_cos.contDiffAt.comp y (contDiffAt_const.mul hT)))
  have hP : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
      windowPoint w n N (smoothTransition z.1) p z.2 - linePoint p z.2) y := by
    refine ContDiffAt.sub ?_ ?_ <;> rw [contDiffAt_euclidean] <;> intro i <;>
      fin_cases i <;> simp only [windowPoint, linePoint, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · exact hX
    · exact hs.mul (hX.sub (hst.mul contDiff_const).contDiffAt)
    · exact (contDiffAt_const.mul
        (contDiff_sin.contDiffAt.comp y (contDiffAt_const.mul hT))).neg
    · exact contDiffAt_const
    · exact contDiffAt_const.mul htan
    · exact contDiffAt_const
  refine hP.congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds hy.1 hy.2)] with z hz
  simp [windowShift, hp, hz.1, hz.2]

/-- The excess is smooth and vanishes away from the last quarter. -/
theorem straightExcess_spec (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    ContDiff ℝ ∞ (straightExcess w) ∧
      (∀ φ, φ ≤ (straightLo w - π / 2) / 2 ∨ straightHi w / 2 ≤ φ → straightExcess w φ = 0) ∧
      (∀ φ, 0 < 1 + straightExcess w φ) ∧
      ∀ φ ∈ Icc (straightLo w) (straightHi w), 1 + straightExcess w φ = (cos φ)⁻¹ := by
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  obtain ⟨he1, he2, -⟩ := windowEnd_bounds hm w
  have hL : straightLo w = (windowLo w - π / 2) / 2 := rfl
  have hH : straightHi w = windowEnd w / 2 := rfl
  have hA : (straightLo w - π / 2) / 2 < straightLo w := by linarith
  have hB : straightHi w < straightHi w / 2 := by linarith
  have hden : ∀ φ, 0 < 1 - straightBump w φ * (1 - cos φ) := by
    intro φ
    set b := straightBump w φ with hb
    have hb0 : 0 ≤ b := mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
    have hb1 : b ≤ 1 := mul_le_one₀ (step_le_one _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
      (sub_le_self _ (step_nonneg _ _ _))
    rcases hb0.eq_or_lt with h | h
    · rw [← h]; norm_num
    have h1 : (straightLo w - π / 2) / 2 < φ := by
      by_contra hle
      rw [hb, straightBump, step_of_le hA (not_lt.1 hle), zero_mul] at h
      exact lt_irrefl _ h
    have h2 : φ < straightHi w / 2 := by
      by_contra hle
      rw [hb, straightBump, step_of_ge hB (not_lt.1 hle), sub_self, mul_zero] at h
      exact lt_irrefl _ h
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
    nlinarith
  refine ⟨((contDiff_const.sub ((((contDiff_step _ _).mul (contDiff_const.sub
    (contDiff_step _ _)))).mul (contDiff_const.sub contDiff_cos))).inv fun φ => (hden φ).ne').sub
      contDiff_const, fun φ hφ => ?_, fun φ => ?_, fun φ hφ => ?_⟩
  · have h : straightBump w φ = 0 := by
      rcases hφ with h | h
      · rw [straightBump, step_of_le hA h, zero_mul]
      · rw [straightBump, step_of_ge hB h, sub_self, mul_zero]
    simp [straightExcess, h]
  · rw [straightExcess, add_sub_cancel]
    exact inv_pos.2 (hden φ)
  · rw [straightExcess, straightBump, step_of_ge hA hφ.1, step_of_le hB hφ.2]
    ring_nf

end FloerLinks.GrigsbyNi.Twisting
