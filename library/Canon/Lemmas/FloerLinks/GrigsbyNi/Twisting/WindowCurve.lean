/-
The straightened strands with turned points in the window.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.Window

/-!
# Strands turned in the window

The straightened strands of a word, with the outer slots turned in the window in the planes
through the line `x = μ a`, `μ = smoothTransition u`, and the straightened loop along the paths
with turns, to which they are equal for `μ = 0`.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.straightR`, `straightZ`: the straightened loop with turns.
* `FloerLinks.GrigsbyNi.Twisting.windowCurve`: the turned strands.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.windowCurve_cases`: the two shapes of a point on the first turn.
* `FloerLinks.GrigsbyNi.Twisting.mem_window_of_slope`: points of slopes in the window.
-/

open Braid Braid.ClosedBraid Set Real
open scoped ContDiff

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : ℕ)

/-- The radii of the straightened loop along the paths with `N` turns. -/
def straightR (N : ℤ) (k : Fin m) (θ : ℝ) : ℝ :=
  straighten w (strandPerm w) k θ *
    pathLoopR (strandPerm w) (windowPath w n N) (windowDepth w) k θ

/-- The heights of the straightened loop along the paths with `N` turns. -/
def straightZ (N : ℤ) (k : Fin m) (θ : ℝ) : ℝ :=
  pathLoopZ (strandPerm w) (windowPath w n N) (windowDepth w) k θ

/-- The straightened strands. -/
def straightPoint (k : Fin m) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (straightR w n 0 k θ, straightZ w n 0 k θ) θ

/-- **The straightened strands turned in the window.** -/
def windowCurve (N : ℤ) (u : ℝ) (k : Fin m) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  straightPoint w n k θ +
    turnPatch (strandPerm w) (windowShift w n N (smoothTransition u)) k θ

variable {w n}

/-- The angles of the straight part. -/
theorem straight_bounds (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) :
    -(π / 2) < straightLo w ∧ straightLo w < windowLo w ∧ windowLo w < windowEnd w ∧
      windowEnd w < straightHi w ∧ straightHi w < 0 := by
  obtain ⟨h1, h2, h3, -⟩ := window_bounds w
  obtain ⟨h4, h5, -⟩ := windowEnd_bounds hm w
  unfold straightLo straightHi
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The straightened loop is a loop of configurations. -/
theorem isConfLoop_straight (hm : 0 < m) (hn : n ≤ m) (N : ℤ) :
    IsConfLoop (strandPerm w) (straightR w n N) (straightZ w n N) := by
  have hp := isBraidPath_windowPath w hn N
  have hc := isConfLoop_pathLoop hp (injective_windowPath w n N)
  obtain ⟨hs, h0, hpos, -⟩ := straightExcess_spec hm w
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  have hst : ∀ k, ContDiff ℝ ∞ (straighten w (strandPerm w) k) := fun k => by
    have h := contDiff_turnPatch (X := ℝ) (E := ℝ) (strandPerm w)
      (lo := (straightLo w - π / 2) / 2) (hi := straightHi w / 2)
      (by linarith [pi_pos]) (by linarith) (g := fun _ _ => straightExcess w)
      (fun _ => hs.comp contDiff_snd) (fun _ _ φ hφ => h0 φ hφ) k
    exact contDiff_const.add (ContDiff.comp
      (g := fun y : ℝ × ℝ => turnPatch (strandPerm w) (fun _ => straightExcess w) k y.2)
      (f := fun θ : ℝ => ((0 : ℝ), θ)) h (contDiff_const.prodMk contDiff_id))
  have hkpos : ∀ k θ, 0 < straighten w (strandPerm w) k θ := fun k θ => hpos _
  have hsame : ∀ k j θ, straighten w (strandPerm w) k θ = straighten w (strandPerm w) j θ :=
    fun _ _ _ => rfl
  refine ⟨fun k => (hst k).mul (hc.contDiff_r k), hc.contDiff_z,
    fun k θ => mul_pos (hkpos k θ) (hc.pos k θ), fun θ k j hr hz => ?_, fun k θ => ?_, hc.shift_z⟩
  · refine hc.inj θ k j (mul_left_cancel₀ (hkpos k θ).ne' ?_) hz
    calc straighten w (strandPerm w) k θ * _ = straightR w n N j θ := hr
      _ = _ := by rw [straightR, hsame k j θ]
  · rw [straightR, straightR, hc.shift_r]
    congr 1
    rw [straighten, straighten, turnPatch_add_two_pi]

/-- At the angle zero nothing is straightened. -/
theorem straighten_zero (hm : 0 < m) (k : Fin m) : straighten w (strandPerm w) k 0 = 1 := by
  obtain ⟨-, h0, -, -⟩ := straightExcess_spec hm w
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  rw [straighten, turnPatch_of_mem _ _ _ ⟨le_rfl, two_pi_pos⟩,
    h0 _ (Or.inl (by linarith [pi_pos])), add_zero]

/-- The shifts follow the strands. -/
theorem windowCurve_add_two_pi (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k : Fin m) (θ : ℝ) :
    windowCurve w n N u k (θ + 2 * π) = windowCurve w n N u (strandPerm w k) θ := by
  have hc := isConfLoop_straight (w := w) (n := n) hm hn 0
  simp only [windowCurve, straightPoint, turnPatch_add_two_pi, hc.shift_r, hc.shift_z]
  congr 1
  simpa using cyl_add_int_mul_two_pi
    (straightR w n 0 (strandPerm w k) θ, straightZ w n 0 (strandPerm w k) θ) θ 1

/-- The turned strands are smooth in both parameters. -/
theorem contDiff_windowCurve (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => windowCurve w n N y.1 k y.2 := by
  have hc := isConfLoop_straight (w := w) (n := n) hm hn 0
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  have hμ : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  exact (contDiff_cyl (((hc.contDiff_r k).prodMk (hc.contDiff_z k)).comp contDiff_snd)
    contDiff_snd).add (contDiff_turnPatch (strandPerm w) (lo := windowLo w) (hi := windowEnd w)
      (by linarith [pi_pos]) (by linarith) (g := fun u => windowShift w n N (smoothTransition u))
      (contDiff_windowShift hn N) (fun u p φ h => windowShift_eq_zero (hμ u) hn h) k)

/-- In the last quarter the paths only turn. -/
theorem windowPath_quarter (N : ℤ) (k : Fin m) {θ : ℝ} (h : θ ∈ Icc (3 * π / 2) (2 * π)) :
    windowPath w n N k (windowDepth w * (θ / (2 * π))) =
      turnSlot n (windowTurns w N (windowDepth w * (θ / (2 * π)))) (strandPerm w k) := by
  refine windowPath_of_length_le w n N k ?_
  have hl : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hq : 3 / 4 ≤ θ / (2 * π) := by rw [le_div_iff₀ two_pi_pos]; linarith [h.1]
  have hD : 0 ≤ windowDepth w := by unfold windowDepth windowStart; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hD)
  unfold windowDepth windowStart
  linarith

/-- In the last quarter the outer straightened strands with turns. -/
theorem straight_quarter (hn : n ≤ m) (N : ℤ) (k : Fin m) {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) 0)
    (hp : (strandPerm w k).val < n) :
    straightR w n N k (φ + 2 * π) = (1 + straightExcess w φ) *
        turnedRadius n (strandPerm w k) (slopeTurns w N (tan φ)) ∧
      straightZ w n N k (φ + 2 * π) =
        turnedHeight n (strandPerm w k) (slopeTurns w N (tan φ)) := by
  have hπ := pi_pos
  have hI : φ + 2 * π ∈ Ico 0 (2 * π) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hI' : φ + 2 * π ∈ Icc (3 * π / 2) (2 * π) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hwp := isBraidPath_windowPath w hn N
  have harc : arctan (tan φ) = φ := arctan_tan hφ.1 (by linarith [hφ.2])
  have hd : windowDepth w * ((φ + 2 * π) / (2 * π)) =
      windowDepth w * ((2 * π + arctan (tan φ)) / (2 * π)) := by rw [harc, add_comm]
  rw [straightR, straightZ, straighten, turnPatch_of_mem _ _ _ hI, add_sub_cancel_right,
    pathLoopR_of_mem_Icc hwp k ⟨hI.1, hI.2.le⟩, pathLoopZ_of_mem_Icc hwp k ⟨hI.1, hI.2.le⟩,
    windowPath_quarter N k hI', hd, ← slopeTurns]
  set s := slopeTurns w N (tan φ)
  set p := strandPerm w k
  have e : turnSlot n s p = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) +
      (((p.val : ℝ) - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) *
        Complex.exp (((-(2 * π * s) : ℝ) : ℂ) * Complex.I) := by
    rw [turnSlot, if_pos hp, middle]
    push_cast
    rfl
  rw [e]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    cos_neg, sin_neg, turnedRadius, turnedHeight, centreRadius]
  constructor <;> ring

/-- In the last quarter the straightened strands rest. -/
theorem straight_zero_quarter (hn : n ≤ m) (k : Fin m) {φ : ℝ} (hφ : φ ∈ Ioo (-(π / 2)) 0) :
    straightR w n 0 k (φ + 2 * π) = (1 + straightExcess w φ) * ((m : ℝ) - (strandPerm w k).val) ∧
      straightZ w n 0 k (φ + 2 * π) = 0 := by
  have hπ := pi_pos
  have hI : φ + 2 * π ∈ Ico 0 (2 * π) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hI' : φ + 2 * π ∈ Icc (3 * π / 2) (2 * π) := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hwp := isBraidPath_windowPath w hn 0
  have h0 : windowTurns w 0 (windowDepth w * ((φ + 2 * π) / (2 * π))) = ((0 : ℤ) : ℝ) := by
    simp [windowTurns]
  rw [straightR, straightZ, straighten, turnPatch_of_mem _ _ _ hI, add_sub_cancel_right,
    pathLoopR_of_mem_Icc hwp k ⟨hI.1, hI.2.le⟩, pathLoopZ_of_mem_Icc hwp k ⟨hI.1, hI.2.le⟩,
    windowPath_quarter 0 k hI', h0, turnSlot_int]
  simp

/-- The straightened strands run along lines. -/
theorem straightPoint_eq_line (hm : 0 < m) (hn : n ≤ m) (k : Fin m) {φ : ℝ}
    (hφ : φ ∈ Icc (straightLo w) (straightHi w)) :
    straightPoint w n k (φ + 2 * π) = linePoint (strandPerm w k) φ := by
  obtain ⟨-, -, -, hval⟩ := straightExcess_spec hm w
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  have hφ' : φ ∈ Ioo (-(π / 2)) 0 := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  obtain ⟨hr, hz⟩ := straight_zero_quarter (w := w) hn k hφ'
  have hc : cos φ ≠ 0 := (cos_pos_of_mem_Ioo ⟨hφ'.1, by linarith [hφ'.2, pi_pos]⟩).ne'
  rw [straightPoint, hr, hz, hval φ hφ]
  ext i
  fin_cases i <;> simp [cyl, linePoint, cos_add_two_pi, sin_add_two_pi, tan_eq_sin_div_cos] <;>
    field_simp

/-- On the straight part the turned strands are the turned points. -/
theorem windowCurve_eq_point (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k : Fin m) {φ : ℝ}
    (hφ : φ ∈ Icc (straightLo w) (straightHi w)) (hp : (strandPerm w k).val < n) :
    windowCurve w n N u k (φ + 2 * π) =
      windowPoint w n N (smoothTransition u) (strandPerm w k) φ := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  have hI : φ + 2 * π ∈ Ico 0 (2 * π) :=
    ⟨by linarith [hφ.1, pi_pos], by linarith [hφ.2]⟩
  rw [windowCurve, straightPoint_eq_line hm hn k hφ, turnPatch_of_mem _ _ _ hI,
    add_sub_cancel_right, windowShift,
    if_pos ⟨hp, by linarith [hφ.1], by linarith [hφ.2]⟩, add_sub_cancel]

/-- **The two shapes of a point on the first turn**: a turned point in the window, or an unmoved
point of the straightened strands. -/
theorem windowCurve_cases (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (u : ℝ) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) :
    ((strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w)) ∧
        windowCurve w n N u k θ =
          windowPoint w n N (smoothTransition u) (strandPerm w k) (θ - 2 * π) ∨
      ¬((strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w)) ∧
        windowCurve w n N u k θ = straightPoint w n k θ := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  by_cases h : (strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w)
  · refine Or.inl ⟨h, ?_⟩
    have := windowCurve_eq_point (w := w) hm hn N u k
      (φ := θ - 2 * π) ⟨by linarith [h.2.1], by linarith [h.2.2]⟩ h.1
    rwa [sub_add_cancel] at this
  · refine Or.inr ⟨h, ?_⟩
    rw [windowCurve, turnPatch_of_mem _ _ _ hθ]
    have h0 : windowShift w n N (smoothTransition u) (strandPerm w k) (θ - 2 * π) = 0 := by
      by_cases hp : (strandPerm w k).val < n
      · refine windowShift_eq_zero ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ hn ?_
        rw [mem_Icc, not_and, not_and, not_le] at h
        rcases le_or_gt (θ - 2 * π) (windowLo w) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (h hp h1.le).le
      · simp [windowShift, hp]
    rw [h0, add_zero]

/-- The factor that straightens lies between one and the secant. -/
theorem straightFactor_bounds (w : List (Fin (m - 1) × Bool)) {φ : ℝ} (hc : 0 < cos φ) :
    1 ≤ 1 + straightExcess w φ ∧ (1 + straightExcess w φ) * cos φ ≤ 1 := by
  have hb' : straightBump w φ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (step_nonneg _ _ _) (sub_nonneg.2 (step_le_one _ _ _)),
      mul_le_one₀ (step_le_one _ _ _) (sub_nonneg.2 (step_le_one _ _ _))
        (sub_le_self _ (step_nonneg _ _ _))⟩
  have hc1 := cos_le_one φ
  have hd : 0 < 1 - straightBump w φ * (1 - cos φ) := by nlinarith [hb'.1, hb'.2]
  rw [straightExcess, add_sub_cancel]
  constructor
  · exact (one_le_inv₀ hd).2 (by nlinarith [hb'.1])
  · rw [inv_mul_le_iff₀ hd]
    nlinarith [hb'.2]

/-- A small slope near the end of the turn leaves a quarter of room beyond the line. -/
theorem quarter_room {M r x t c : ℝ} (hM : 1 ≤ M) (hr : 1 ≤ r) (hrM : r ≤ M)
    (ht : t ^ 2 * (16 * M ^ 2) ≤ 1) (hc : 1 - t ^ 2 / 2 ≤ c) (hx : r * c ≤ x) :
    r - 1 / 4 ≤ x := by
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ r by linarith),
    mul_le_mul_of_nonneg_right hrM (sq_nonneg t),
    mul_nonneg (sub_nonneg.2 hM) (mul_nonneg (show 0 ≤ M by linarith) (sq_nonneg t))]

/-- The cosine is at least the parabola in the tangent. -/
theorem one_sub_sq_tan_le_cos {φ : ℝ} (hc : 0 < cos φ) : 1 - tan φ ^ 2 / 2 ≤ cos φ := by
  have h := inv_sqrt_one_add_tan_sq hc
  have hs : √(1 + tan φ ^ 2) ≤ 1 + tan φ ^ 2 / 2 := by
    rw [sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [sq_nonneg (tan φ ^ 2)]⟩
  have hs0 : 0 < √(1 + tan φ ^ 2) := sqrt_pos.2 (by positivity)
  rw [← h, ← mul_le_mul_iff_left₀ hs0, inv_mul_cancel₀ hs0.ne']
  rcases le_total (1 - tan φ ^ 2 / 2) 0 with h0 | h0
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hs h0, sq_nonneg (tan φ ^ 2)]

/-- A slope of the window at a point beyond the line gives an outer slot after the beginning of
the window. -/
theorem lower_of_slope (hm : 0 < m) (hn : n ≤ m) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) {b : ℝ} (hb : b ∈ Icc 0 (pushLine m n)) {s : ℝ}
    (hs : s ∈ Ioo (tan (windowLo w)) (tan (windowHi w)))
    (hx : (m : ℝ) - n + 1 ≤ straightPoint w n k θ 0 ∨
      b = pushLine m n ∧ b < straightPoint w n k θ 0)
    (hy : straightPoint w n k θ 1 = s * (straightPoint w n k θ 0 - b)) :
    (strandPerm w k).val < n ∧ θ - 2 * π ∈ Ioo (windowLo w) 0 ∧
      tan (θ - 2 * π) = s * ((straightPoint w n k θ 0 - b) / straightPoint w n k θ 0) ∧
      ((m : ℝ) - (strandPerm w k).val) * cos (θ - 2 * π) ≤ straightPoint w n k θ 0 := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  obtain ⟨he1, he2, he3⟩ := windowEnd_bounds hm w
  obtain ⟨hsp, -⟩ := tan_windowHi w
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : pushLine m n = (m : ℝ) - n + 1 / 2 := rfl
  set x := straightPoint w n k θ 0 with hxdef
  have hx0 : 0 < x - b ∧ 0 < x := by
    rcases hx with h | ⟨rfl, h⟩
    · exact ⟨by linarith [hb.2], by linarith⟩
    · exact ⟨by linarith, by linarith [hb.1]⟩
  have hs0 : s < 0 := hs.2.trans (tan_windowHi w).2
  have hpos := (isConfLoop_straight (w := w) (n := n) hm hn 0).pos k θ
  have hc : 0 < cos θ := by
    by_contra hle
    have : x ≤ 0 := by
      rw [hxdef, straightPoint]
      simp [cyl]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.1 hle)
    linarith [hx0.2]
  have hy0 : straightPoint w n k θ 1 < 0 := by
    rw [hy]
    exact mul_neg_of_neg_of_pos hs0 hx0.1
  have hsin : sin θ < 0 := by
    by_contra hle
    have : 0 ≤ straightPoint w n k θ 1 := by
      simp [straightPoint, cyl]
      exact mul_nonneg hpos.le (not_lt.1 hle)
    linarith
  set φ := θ - 2 * π with hφdef
  have hφ : φ ∈ Ioo (-(π / 2)) 0 := by
    refine ⟨?_, by linarith [hθ.2]⟩
    by_contra hle
    rcases le_or_gt θ π with h1 | h1
    · linarith [sin_nonneg_of_nonneg_of_le_pi hθ.1 h1]
    · have := cos_nonpos_of_pi_div_two_le_of_le (x := θ) (by linarith [pi_pos]) (by linarith)
      linarith
  have hθφ : θ = φ + 2 * π := by rw [hφdef]; ring
  obtain ⟨hr, -⟩ := straight_zero_quarter (w := w) hn k hφ
  have hxval : x = straightR w n 0 k θ * cos φ := by
    rw [hxdef, hφdef, cos_sub_two_pi]
    simp [straightPoint, cyl]
  have htan : tan φ = s * ((x - b) / x) := by
    rw [tan_eq_sin_div_cos, hφdef, sin_sub_two_pi, cos_sub_two_pi, mul_div_assoc', ← hy,
      show straightPoint w n k θ 1 = straightR w n 0 k θ * sin θ by simp [straightPoint, cyl],
      hxdef, show straightPoint w n k θ 0 = straightR w n 0 k θ * cos θ by
        simp [straightPoint, cyl], mul_div_mul_left _ _ hpos.ne']
  have hratio : (x - b) / x ≤ 1 := by rw [div_le_one hx0.2]; linarith [hb.1]
  have hlow : tan (windowLo w) < tan φ := by
    rw [htan]
    nlinarith [hs.1, div_pos hx0.1 hx0.2]
  have hlow' : windowLo w < φ := by
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with h | h
    · rw [h] at hlow; exact lt_irrefl _ hlow
    · linarith [tan_lt_tan_of_lt_of_lt_pi_div_two hφ.1 (by linarith [pi_pos]) h]
  have hfac := straightFactor_bounds w (φ := φ) (by rwa [hφdef, cos_sub_two_pi])
  have hxle : x ≤ (m : ℝ) - (strandPerm w k).val := by
    have h0 : (0 : ℝ) ≤ (m : ℝ) - (strandPerm w k).val := by
      have : ((strandPerm w k).val : ℝ) ≤ m := by exact_mod_cast (strandPerm w k).2.le
      linarith
    rw [hxval, hθφ, hr, mul_comm (1 + straightExcess w φ), mul_assoc]
    exact mul_le_of_le_one_right h0 hfac.2
  have hp : (strandPerm w k).val < n := by
    by_contra hge
    have : (n : ℝ) ≤ (strandPerm w k).val := by exact_mod_cast not_lt.1 hge
    rcases hx with h | ⟨rfl, h⟩
    · linarith
    · rw [ha] at h; linarith
  refine ⟨hp, ⟨hlow', hφ.2⟩, htan, ?_⟩
  show _ ≤ x
  rw [hxval, hθφ, hr]
  have hc0 : 0 ≤ cos φ := by
    rw [hφdef, cos_sub_two_pi]
    exact hc.le
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ?_ hfac.1) hc0
  have : ((strandPerm w k).val : ℝ) ≤ m := by exact_mod_cast (strandPerm w k).2.le
  linarith

/-- A slope of the window at a point beyond the line. -/
theorem mem_window_of_slope (hm : 0 < m) (hn : n ≤ m) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) {b : ℝ} (hb : b ∈ Icc 0 (pushLine m n)) {s : ℝ}
    (hs : s ∈ Ioo (tan (windowLo w)) (tan (windowHi w)))
    (hx : (m : ℝ) - n + 1 ≤ straightPoint w n k θ 0 ∨
      b = pushLine m n ∧ b < straightPoint w n k θ 0)
    (hy : straightPoint w n k θ 1 = s * (straightPoint w n k θ 0 - b)) :
    (strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w) := by
  obtain ⟨hp, hφ, htan, hxr⟩ := lower_of_slope hm hn k hθ hb hs hx hy
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  obtain ⟨he1, he2, he3⟩ := windowEnd_bounds hm w
  obtain ⟨hsp, -⟩ := tan_windowHi w
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : pushLine m n = (m : ℝ) - n + 1 / 2 := rfl
  have hn' : (n : ℝ) ≤ m := by exact_mod_cast hn
  set x := straightPoint w n k θ 0 with hxdef
  set φ := θ - 2 * π with hφdef
  have hx0 : 0 < x - b ∧ 0 < x := by
    rcases hx with h | ⟨rfl, h⟩
    · exact ⟨by linarith [hb.2], by linarith⟩
    · exact ⟨by linarith, by linarith [hb.1]⟩
  refine ⟨hp, hφ.1.le, ?_⟩
  by_contra hgt
  have hgt' : windowEnd w < φ := not_le.1 hgt
  have htgt : tan (windowHi w) / (4 * m) < tan φ := by
    rw [← he3]
    exact tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [hφ.2, pi_pos]) hgt'
  have hrp : (m : ℝ) - n + 1 ≤ (m : ℝ) - (strandPerm w k).val := by
    have : ((strandPerm w k).val : ℝ) + 1 ≤ n := by exact_mod_cast hp
    linarith
  have hT : -(1 / (4 * m)) < tan φ := by
    refine lt_of_le_of_lt ?_ htgt
    rw [neg_le, ← neg_div, div_le_div_iff_of_pos_right (by positivity)]
    linarith
  have hT0 : tan φ < 0 := tan_neg_of_neg_of_pi_div_two_lt hφ.2 (by linarith)
  have hc' : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith [hφ.2, pi_pos]⟩
  -- the point is at least a quarter beyond the line
  have hxge : pushLine m n + 1 / 4 ≤ x := by
    have h1 : ((m : ℝ) - (strandPerm w k).val) * cos φ ≤ x := by
      exact hxr
    have h2 : tan φ ^ 2 * (16 * (m : ℝ) ^ 2) ≤ 1 := by
      have h3 : -(tan φ) * (4 * m) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hT.le (show (0 : ℝ) ≤ 4 * m by positivity)
        rw [neg_mul, one_div_mul_cancel (by positivity)] at this
        linarith
      have h4 : 0 ≤ -(tan φ) * (4 * m) := mul_nonneg (by linarith) (by positivity)
      calc tan φ ^ 2 * (16 * (m : ℝ) ^ 2) = (-(tan φ) * (4 * m)) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ h4 h3
    have h5 := quarter_room hm1 (by linarith) (by
      have : (0 : ℝ) ≤ (strandPerm w k).val := Nat.cast_nonneg _
      linarith) h2 (one_sub_sq_tan_le_cos hc') h1
    linarith
  have hbad : 1 / (4 * (m : ℝ)) ≤ (x - b) / x := by
    rw [div_le_div_iff₀ (by positivity) hx0.2]
    nlinarith [hb.2]
  have h1 := mul_le_mul_of_nonpos_left hbad (hs.2.trans (tan_windowHi w).2).le
  have h2 : s * (1 / (4 * (m : ℝ))) < tan (windowHi w) / (4 * m) := by
    rw [mul_one_div, div_lt_div_iff_of_pos_right (by positivity)]
    exact hs.2
  linarith


end FloerLinks.GrigsbyNi.Twisting
