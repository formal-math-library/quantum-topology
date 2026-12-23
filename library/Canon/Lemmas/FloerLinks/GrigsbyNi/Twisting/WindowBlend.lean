/-
Blending the turned loop with the loop turned in the window.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowFamily
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.WindowPhase

/-!
# Turning before and after the push

Pushed about the line, a point of the straightened strands and the point of the strands turned in
the window have the same height above the annulus.  Turning the square over the first by the phase
of that height, and leaving the square over the second, gives two links whose squares are joined
by straight segments.  On these segments no two points meet and no velocity vanishes.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.twistBlend`: the points of the segments.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.annularIsotopic_windowBlend`: the twist of the pushed
  straightened strands is annularly isotopic to the shrunk push of the turned strands.
-/

open Braid Braid.ClosedBraid Knot Set Real
open FloerLinks.GrigsbyNi.Braiding
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m n l : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- The height above the annulus of the image of a point pushed about the line `x = a`. -/
def lineHeight (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ⟨p 0 - a, p 1⟩ / (2 * π)

/-- The square coordinate of the image of a point pushed about the line `x = a`. -/
def lineSquare (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(√((p 0 - a) ^ 2 + p 1 ^ 2) - 1) / (√((p 0 - a) ^ 2 + p 1 ^ 2) + 1),
    -(2 * arctan (p 2) / π)⟩

/-- The coordinates above a pushed point. -/
theorem cylPoint_pushMap_zero {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : p ∉ obstacle a 0) :
    cylPoint (pushMap a 0 p) = (lineSquare a p, lineHeight a p) := by
  have h2 := notMem_obstacle_zero.1 h
  set ρ := √((p 0 - a) ^ 2 + p 1 ^ 2) with hρdef
  have hρ : 0 < ρ := sqrt_pos.2 h2
  have hρ2 : ρ ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 := sq_sqrt h2.le
  set k := (1 + 2 * ρ) / ((1 + ρ) * ρ) with hkdef
  have hk : 0 < k := by positivity
  have e0 : pushMap a 0 p 0 = (p 0 - a) * k := by simp [pushMap_zero, squash, hkdef, hρdef]
  have e1 : pushMap a 0 p 1 = p 1 * k := by simp [pushMap_zero, squash, hkdef, hρdef]
  have e2 : pushMap a 0 p 2 = 1 / 2 + arctan (p 2) / π := by simp [pushMap_zero, squash]
  have hnorm : √(((p 0 - a) * k) ^ 2 + (p 1 * k) ^ 2) = ρ * k := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, mul_pow, mul_pow, hρ2]
    ring
  have harg : Complex.arg (⟨(p 0 - a) * k, p 1 * k⟩ : ℂ) =
      Complex.arg (⟨p 0 - a, p 1⟩ : ℂ) := by
    rw [show (⟨(p 0 - a) * k, p 1 * k⟩ : ℂ) = (k : ℂ) * ⟨p 0 - a, p 1⟩ from
      Complex.ext (by simp [mul_comm]) (by simp [mul_comm]), Complex.arg_real_mul _ hk]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [cylPoint, lineSquare, e0, e1, hnorm, ← hρdef]
    rw [hkdef]
    field_simp
    ring
  · simp only [cylPoint, lineSquare, e2]
    ring
  · simp only [cylPoint, lineHeight, e0, e1, harg]

/-- At one height the gluing map is affine in the square. -/
theorem closureMap_combination (v : ℝ) (z z' : ℂ) (h : ℝ) :
    closureMap ((1 - v) • z + v • z', h) =
      (1 - v) • closureMap (z, h) + v • closureMap (z', h) := by
  ext i
  fin_cases i <;> simp [closureMap] <;> ring

/-- Straightened strands follow the permutation. -/
theorem straightPoint_add_two_pi (hm : 0 < m) (hn : n ≤ m) (k : Fin m) (θ : ℝ) :
    straightPoint w n k (θ + 2 * π) = straightPoint w n (strandPerm w k) θ := by
  have hc := isConfLoop_straight (w := w) (n := n) hm hn 0
  rw [straightPoint, straightPoint, hc.shift_r, hc.shift_z]
  simpa using cyl_add_int_mul_two_pi
    (straightR w n 0 (strandPerm w k) θ, straightZ w n 0 (strandPerm w k) θ) θ 1

/-- The straightened strands miss the line. -/
theorem straightPoint_notMem (hm : 0 < m) (hn : n ≤ m) (k : Fin m) (θ : ℝ) :
    straightPoint w n k θ ∉ obstacle (pushLine m n) 0 :=
  cyl_notMem_obstacle (pushLine_pos hn) le_rfl (isConfLoop_straight hm hn 0)
    (baseOff_straight hn 0) _ _

/-- On the straight part of an outer slot both points have the slope of the plane. -/
theorem straight_window_data (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) {θ : ℝ}
    (hp : (strandPerm w k).val < n) (hφ : θ - 2 * π ∈ Icc (straightLo w) (straightHi w)) :
    windowSlope (pushLine m n) 1 ((m : ℝ) - (strandPerm w k).val) (θ - 2 * π) < 0 ∧
      lineHeight (pushLine m n) (straightPoint w n k θ) = arctan (windowSlope (pushLine m n) 1
        ((m : ℝ) - (strandPerm w k).val) (θ - 2 * π)) / (2 * π) ∧
      straightPoint w n k θ = linePoint (strandPerm w k) (θ - 2 * π) ∧
      windowCurve w n N 1 k θ = windowPoint w n N 1 (strandPerm w k) (θ - 2 * π) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  set φ := θ - 2 * π with hφdef
  have hθ : θ = φ + 2 * π := by rw [hφdef]; ring
  have hφ' : φ ∈ Ioo (-(π / 2)) 0 := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have htan : tan φ < 0 := tan_neg_of_neg_of_pi_div_two_lt hφ'.2 hφ'.1
  have hS := straightPoint_eq_line (w := w) hm hn k hφ
  have hW := windowCurve_eq_point (w := w) hm hn N 1 k hφ hp
  rw [← hθ] at hS hW
  rw [smoothTransition.one] at hW
  set r := (m : ℝ) - (strandPerm w k).val with hrdef
  set s := windowSlope (pushLine m n) 1 r φ with hsdef
  have hs : s < 0 :=
    ((windowSlope_bounds hp hn ⟨zero_le_one, le_rfl⟩ htan.le).2).trans_lt htan
  have hra : 0 < r - pushLine m n := by
    have := half_le_sub hp (μ := 1) ⟨zero_le_one, le_rfl⟩ hn
    rw [one_mul] at this
    linarith
  refine ⟨hs, ?_, hS, hW⟩
  set z : ℂ := ⟨r - pushLine m n, r * tan φ⟩ with hz
  have hh : lineHeight (pushLine m n) (straightPoint w n k θ) = Complex.arg z / (2 * π) := by
    simp [lineHeight, hS, linePoint, hz, hrdef]
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < z.re from hra)))
  rw [hh, ← arctan_tan ha.1 ha.2, Complex.tan_arg]
  simp [hz, hsdef, windowSlope]

/-- **The turned strands keep the directions about the line.** -/
theorem exists_windowCurve_direction (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) (θ : ℝ) :
    ∃ c : ℝ, 0 < c ∧ windowCurve w n N 1 k θ 0 - pushLine m n =
        c * (straightPoint w n k θ 0 - pushLine m n) ∧
      windowCurve w n N 1 k θ 1 = c * straightPoint w n k θ 1 := by
  obtain ⟨h, hI⟩ := swept_eq_first_turn
    (P := fun k θ => (straightPoint w n k θ, windowCurve w n N 1 k θ))
    (fun k θ => Prod.ext (straightPoint_add_two_pi hm hn k θ)
      (windowCurve_add_two_pi hm hn N 1 k θ)) k θ
  obtain ⟨hS, hW⟩ := Prod.ext_iff.1 h
  simp only at hS hW
  rw [hS, hW]
  generalize (strandPerm w ^ turns θ) k = k' at *
  generalize θ - turns θ * (2 * π) = x at *
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  rcases windowCurve_cases hm hn N 1 k' hI with ⟨hw', -⟩ | ⟨-, he⟩
  · obtain ⟨-, -, eS, eW⟩ := straight_window_data (θ := x) hm hn N k' hw'.1
      ⟨by linarith [hw'.2.1], by linarith [hw'.2.2]⟩
    obtain ⟨-, hX, hY⟩ := windowPoint_one_neg (w := w) hn N (μ := 1) ⟨zero_le_one, le_rfl⟩ hw'.1
      (φ := x - 2 * π) ⟨by linarith [hw'.2.1], by linarith [hw'.2.2]⟩
    have hr := half_le_sub hw'.1 (μ := 1) ⟨zero_le_one, le_rfl⟩ hn
    rw [one_mul] at hr
    rw [eS, eW]
    refine ⟨(windowPoint w n N 1 (strandPerm w k') (x - 2 * π) 0 - pushLine m n) /
      ((m : ℝ) - (strandPerm w k').val - pushLine m n), div_pos (by linarith) (by linarith),
      ?_, ?_⟩
    · simp only [linePoint, Matrix.cons_val_zero]
      rw [div_mul_cancel₀ _ (by linarith)]
    · rw [hY]
      simp only [linePoint, Matrix.cons_val_one, Matrix.cons_val_zero, windowSlope, one_mul]
      ring
  · exact ⟨1, one_pos, by rw [he, one_mul], by rw [he, one_mul]⟩

/-- The straightened and the turned point have one height. -/
theorem lineHeight_windowCurve (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) (θ : ℝ) :
    lineHeight (pushLine m n) (windowCurve w n N 1 k θ) =
      lineHeight (pushLine m n) (straightPoint w n k θ) := by
  obtain ⟨c, hc, h0, h1⟩ := exists_windowCurve_direction (w := w) hm hn N k θ
  rw [lineHeight, lineHeight, h0, h1,
    show (⟨c * (straightPoint w n k θ 0 - pushLine m n), c * straightPoint w n k θ 1⟩ : ℂ) =
      (c : ℂ) * ⟨straightPoint w n k θ 0 - pushLine m n, straightPoint w n k θ 1⟩ from
      Complex.ext (by simp) (by simp), Complex.arg_real_mul _ hc]

/-- **A point of the segment from the turned pushed point to the pushed turned point.** -/
def twistBlend (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (v : ℝ) (k : Fin m) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 - v) • annularTwist (windowPhase w N) (1 / 2)
      (pushMap (pushLine m n) 0 (straightPoint w n k θ)) +
    v • annularTwist (fun _ => 0) (1 / 2)
      (pushMap (pushLine m n) 0 (windowCurve w n N 1 k θ))

/-- The square coordinate of the point of the segment. -/
def blendSquare (w : List (Fin (m - 1) × Bool)) (n : ℕ) (N : ℤ) (v : ℝ) (k : Fin m) (θ : ℝ) : ℂ :=
  (1 - v) • (turnBy (windowPhase w N) (1 / 2) (lineSquare (pushLine m n) (straightPoint w n k θ),
      lineHeight (pushLine m n) (straightPoint w n k θ))).1 +
    v • (((1 / 2 : ℝ) : ℂ) * lineSquare (pushLine m n) (windowCurve w n N 1 k θ))

/-- The segment lies over the straightened point. -/
theorem twistBlend_eq (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (v : ℝ) (k : Fin m) (θ : ℝ) :
    twistBlend w n N v k θ = closureMap (blendSquare w n N v k θ,
      lineHeight (pushLine m n) (straightPoint w n k θ)) := by
  rw [blendSquare, closureMap_combination, twistBlend, annularTwist, annularTwist,
    cylPoint_pushMap_zero (straightPoint_notMem hm hn k θ),
    cylPoint_pushMap_zero (windowCurve_notMem hm hn N 1 k θ), lineHeight_windowCurve hm hn]
  simp [turnBy]

/-- The segment stays over the open square. -/
theorem abs_blendSquare_lt (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (k : Fin m) (θ : ℝ) :
    |(blendSquare w n N v k θ).re| < 1 ∧ |(blendSquare w n N v k θ).im| < 1 := by
  have h0 := inSquare_of_le_half (pushMap_mem (straightPoint_notMem (w := w) hm hn k θ))
    (windowPhase w N) (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
  have h1 := inSquare_of_le_half (pushMap_mem (windowCurve_notMem (w := w) hm hn N 1 k θ))
    (fun _ => 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
  rw [InSquare, cylPoint_pushMap_zero (straightPoint_notMem hm hn k θ)] at h0
  rw [InSquare, cylPoint_pushMap_zero (windowCurve_notMem hm hn N 1 k θ)] at h1
  have key : ∀ x y : ℝ, |x| < 1 → |y| < 1 → |(1 - v) * x + v * y| < 1 := fun x y hx hy => by
    have hx' : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hx
    have hy' : y ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 hy
    have := convex_Ioo (-1 : ℝ) 1 hx' hy' (sub_nonneg.2 hv.2) hv.1 (sub_add_cancel 1 v)
    rw [smul_eq_mul, smul_eq_mul] at this
    exact abs_lt.2 this
  simp only [blendSquare, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul]
  constructor
  · refine key _ _ h0.1 ?_
    simpa [turnBy] using h1.1
  · refine key _ _ h0.2 ?_
    simpa [turnBy] using h1.2

/-- The segments stay in `A × I`. -/
theorem twistBlend_mem (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (k : Fin m) (θ : ℝ) : twistBlend w n N v k θ ∈ thickenedAnnulus := by
  rw [twistBlend_eq hm hn]
  exact closureMap_mem_of_square (abs_blendSquare_lt hm hn N hv k θ).1
    (abs_blendSquare_lt hm hn N hv k θ).2

/-- A height at which the phase is not whole is met only by turned points. -/
theorem mem_window_of_phase (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π))
    (h : ∀ j : ℤ, windowPhase w N (lineHeight (pushLine m n) (straightPoint w n k θ)) ≠ j) :
    (strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w) := by
  obtain ⟨hD, hS, hS'⟩ := windowDepth_bounds w
  obtain ⟨hlo, hlh, hhi, -⟩ := window_bounds w
  set z : ℂ := ⟨straightPoint w n k θ 0 - pushLine m n, straightPoint w n k θ 1⟩ with hz
  have hmem : Int.fract (Complex.arg z / (2 * π)) ∈
      Ioo (windowStart w / windowDepth w) ((windowStart w + 1) / windowDepth w) := by
    by_contra hout
    obtain ⟨j, hj⟩ := windowPhase_eq_int w N (h := Complex.arg z / (2 * π)) hout
    exact h j hj
  have ha1 := Complex.neg_pi_lt_arg z
  have ha2 := Complex.arg_le_pi z
  have hhalf : 1 / 2 < windowStart w / windowDepth w := by
    rw [lt_div_iff₀ hD]
    linarith
  have hfl : ⌊Complex.arg z / (2 * π)⌋ = -1 := by
    refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_one, le_div_iff₀ two_pi_pos]
      linarith
    · rw [Int.cast_neg, Int.cast_one, neg_add_cancel]
      by_contra hle
      have hb : Complex.arg z / (2 * π) ≤ 1 / 2 := by
        rw [div_le_iff₀ two_pi_pos]
        linarith
      rw [Int.fract_eq_self.2 ⟨not_lt.1 hle, by linarith⟩] at hmem
      linarith [hmem.1]
  have harg : Complex.arg z ∈ Ioo (windowLo w) (windowHi w) := by
    rw [Int.fract, hfl] at hmem
    have e : Complex.arg z = 2 * π * (Complex.arg z / (2 * π) - ((-1 : ℤ) : ℝ)) - 2 * π := by
      field_simp
      push_cast
      ring
    have := mul_lt_mul_of_pos_left hmem.1 two_pi_pos
    have := mul_lt_mul_of_pos_left hmem.2 two_pi_pos
    unfold windowLo windowHi
    constructor <;> linarith
  have hz0 : z ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    have := notMem_obstacle_zero.1 (straightPoint_notMem (w := w) hm hn k θ)
    simp only [hz, Complex.zero_re, Complex.zero_im] at hre him
    simp [hre, him] at this
  have hre : 0 < z.re :=
    (Complex.abs_arg_lt_pi_div_two_iff.1 (abs_lt.2
      ⟨by linarith [harg.1], by linarith [harg.2, pi_pos]⟩)).resolve_right hz0
  refine mem_window_of_slope hm hn k hθ ⟨(pushLine_pos hn).le, le_rfl⟩ (s := tan (Complex.arg z))
    ⟨tan_lt_tan_of_lt_of_lt_pi_div_two hlo (by linarith [harg.2, pi_pos]) harg.1,
      tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [harg.1]) (by linarith [pi_pos]) harg.2⟩
    (Or.inr ⟨rfl, sub_pos.1 hre⟩) ?_
  rw [Complex.tan_arg, show straightPoint w n k θ 0 - pushLine m n = z.re from rfl,
    div_mul_cancel₀ _ hre.ne']

/-- Where the phase is whole nothing is turned. -/
theorem windowCurve_eq_of_phase (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) {j : ℤ}
    (hj : windowPhase w N (lineHeight (pushLine m n) (straightPoint w n k θ)) = j) :
    windowCurve w n N 1 k θ = straightPoint w n k θ := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  rcases windowCurve_cases hm hn N 1 k hθ with ⟨hW, -⟩ | ⟨-, he⟩
  · obtain ⟨hs, hh, eS, eW⟩ := straight_window_data (θ := θ) hm hn N k hW.1
      ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩
    obtain ⟨i, hi⟩ := exists_windowPhase_arctan w N hs
    rw [hh, hi] at hj
    rw [eS, eW, windowPoint_eq_line ⟨zero_le_one, le_rfl⟩ hn hW.1 (j := j - i)
      (by push_cast; linarith)]
  · exact he

/-- Where the phase is whole the segment is one point, over the straightened point. -/
theorem blendSquare_of_phase (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (v : ℝ) (k : Fin m) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * π)) {j : ℤ}
    (hj : windowPhase w N (lineHeight (pushLine m n) (straightPoint w n k θ)) = j) :
    blendSquare w n N v k θ =
      ((1 / 2 : ℝ) : ℂ) * lineSquare (pushLine m n) (straightPoint w n k θ) := by
  have hexp : Complex.exp (((2 * π * (j : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((2 * π * (j : ℝ) : ℝ) : ℂ) * Complex.I = (j : ℂ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  simp only [blendSquare, turnBy, hj, hexp, mul_one, windowCurve_eq_of_phase hm hn N k hθ hj,
    ← add_smul, sub_add_cancel, one_smul]

/-- The horizontal distance from the line in a plane of slope `s`. -/
theorem sqrt_sq_add_slope {x s : ℝ} (hx : 0 ≤ x) : √(x ^ 2 + (s * x) ^ 2) = x * √(1 + s ^ 2) := by
  rw [show x ^ 2 + (s * x) ^ 2 = x ^ 2 * (1 + s ^ 2) by ring, sqrt_mul (sq_nonneg x), sqrt_sq hx]

/-- The squashed radius rises with the radius. -/
theorem squashedRadius_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - 1) / (x + 1) - (y - 1) / (y + 1) = 2 / ((x + 1) * (y + 1)) * (x - y) := by
  field_simp
  ring

/-- The segments on the straight part of an outer slot in coordinates. -/
theorem blendSquare_window (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (v : ℝ) (k : Fin m) {θ : ℝ}
    (hW : (strandPerm w k).val < n ∧ θ - 2 * π ∈ Icc (windowLo w) (windowEnd w)) :
    let r := (m : ℝ) - (strandPerm w k).val
    let s := windowSlope (pushLine m n) 1 r (θ - 2 * π)
    let T := slopeTurns w N s
    let ρ₀ := (r - pushLine m n) * √(1 + s ^ 2)
    let ρ := (turnedRadius n (strandPerm w k) T - pushLine m n) * √(1 + s ^ 2)
    (blendSquare w n N v k θ).re =
        (1 - v) * ((ρ₀ - 1) / (ρ₀ + 1) * cos (2 * π * T) / 2) +
          v * ((ρ - 1) / (ρ + 1) / 2) ∧
      (blendSquare w n N v k θ).im =
        (1 - v) * ((ρ₀ - 1) / (ρ₀ + 1) * sin (2 * π * T) / 2) +
          v * (-(2 * arctan (turnedHeight n (strandPerm w k) T) / π) / 2) := by
  intro r s T ρ₀ ρ
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  obtain ⟨hs, hh, eS, eW⟩ := straight_window_data (θ := θ) hm hn N k hW.1
    ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩
  obtain ⟨i, hi⟩ := exists_windowPhase_arctan w N hs
  have hr : 1 / 2 ≤ r - pushLine m n := by
    simpa using half_le_sub hW.1 (μ := 1) ⟨zero_le_one, le_rfl⟩ hn
  obtain ⟨-, hX, -⟩ := windowPoint_one_neg (w := w) hn N (μ := 1) ⟨zero_le_one, le_rfl⟩ hW.1
    (φ := θ - 2 * π) ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩
  simp only [windowPoint, Matrix.cons_val_zero, one_mul] at hX
  have hρ₀ : √((linePoint (strandPerm w k) (θ - 2 * π) 0 - pushLine m n) ^ 2 +
      linePoint (strandPerm w k) (θ - 2 * π) 1 ^ 2) = ρ₀ := by
    have e : r * tan (θ - 2 * π) = s * (r - pushLine m n) := by
      simp only [s, windowSlope, one_mul]
      rw [div_mul_cancel₀ _ (by linarith)]
    simp only [linePoint, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e]
    exact sqrt_sq_add_slope (by linarith)
  have hρ : √((windowPoint w n N 1 (strandPerm w k) (θ - 2 * π) 0 - pushLine m n) ^ 2 +
      windowPoint w n N 1 (strandPerm w k) (θ - 2 * π) 1 ^ 2) = ρ := by
    simp only [windowPoint, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    exact sqrt_sq_add_slope (by linarith)
  have hang : 2 * π * (T + i) = 2 * π * T + i * (2 * π) := by ring
  have hL2 : linePoint (strandPerm w k) (θ - 2 * π) 2 = 0 := by simp [linePoint]
  have hP2 : windowPoint w n N 1 (strandPerm w k) (θ - 2 * π) 2 =
      turnedHeight n (strandPerm w k) T := by simp [windowPoint, T, s, r]
  rw [eS] at hh
  simp only [blendSquare, turnBy, eS, eW, hh, hi, lineSquare, hρ₀, hρ, hL2, hP2,
    arctan_zero, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  rw [show slopeTurns w N (windowSlope (pushLine m n) 1 ((m : ℝ) - (strandPerm w k).val)
    (θ - 2 * π)) = T from rfl, hang, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  constructor <;> ring

/-- **The segments meet only as the permutation prescribes.** -/
theorem twistBlend_eq_imp (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (k j : Fin m) (θ θ' : ℝ) (h : twistBlend w n N v k θ = twistBlend w n N v j θ') :
    ∃ i : ℤ, θ = θ' + i * (2 * π) ∧ (strandPerm w ^ i) k = j := by
  refine swept_eq_imp (P := twistBlend w n N v) (fun k θ => ?_)
    (fun k j θ hθ θ' hθ' h => ?_) k j θ θ' h
  · simp only [twistBlend, straightPoint_add_two_pi hm hn, windowCurve_add_two_pi hm hn]
  rw [twistBlend_eq hm hn, twistBlend_eq hm hn] at h
  obtain ⟨hz, q, hq⟩ := (closureMap_eq_iff_of_re
    (by linarith [(abs_lt.1 (abs_blendSquare_lt (w := w) hm hn N hv k θ).1).1])
    (by linarith [(abs_lt.1 (abs_blendSquare_lt (w := w) hm hn N hv j θ').1).1])).1 h
  have hhq : lineHeight (pushLine m n) (straightPoint w n k θ) =
      lineHeight (pushLine m n) (straightPoint w n j θ') := by
    have hb : ∀ p, -(1 / 2) < lineHeight (pushLine m n) p ∧
        lineHeight (pushLine m n) p ≤ 1 / 2 := fun p => by
      constructor <;> unfold lineHeight
      · rw [lt_div_iff₀ two_pi_pos]
        linarith [Complex.neg_pi_lt_arg (⟨p 0 - pushLine m n, p 1⟩ : ℂ)]
      · rw [div_le_iff₀ two_pi_pos]
        linarith [Complex.arg_le_pi (⟨p 0 - pushLine m n, p 1⟩ : ℂ)]
    have hlt : |(q : ℝ)| < 1 := by
      obtain ⟨a1, a2⟩ := hb (straightPoint w n k θ)
      obtain ⟨a3, a4⟩ := hb (straightPoint w n j θ')
      simp only at hq
      rw [abs_lt]
      constructor <;> linarith
    simpa [Int.abs_lt_one_iff.1 (show |q| < 1 by exact_mod_cast hlt)] using hq
  simp only at hz
  by_cases hint : ∃ i : ℤ, windowPhase w N (lineHeight (pushLine m n) (straightPoint w n k θ)) = i
  · obtain ⟨i, hi⟩ := hint
    rw [blendSquare_of_phase hm hn N v k hθ hi,
      blendSquare_of_phase hm hn N v j hθ' (hhq ▸ hi)] at hz
    have hsq := mul_left_cancel₀ (by norm_num) hz
    have e : pushMap (pushLine m n) 0 (straightPoint w n k θ) =
        pushMap (pushLine m n) 0 (straightPoint w n j θ') := by
      rw [← closureMap_cylPoint (pushMap _ _ _), cylPoint_pushMap_zero
        (straightPoint_notMem hm hn k θ), hsq, hhq, ← cylPoint_pushMap_zero
        (straightPoint_notMem hm hn j θ'), closureMap_cylPoint]
    refine straightPoint_eq_imp (w := w) (n := n) hm hn hθ hθ' ?_
    rw [← pullMap_pushMap (straightPoint_notMem hm hn k θ), e,
      pullMap_pushMap (straightPoint_notMem hm hn j θ')]
  push Not at hint
  have hW := mem_window_of_phase hm hn N k hθ hint
  have hW' := mem_window_of_phase hm hn N j hθ' (fun i hi => hint i (hhq ▸ hi))
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  obtain ⟨-, hh, -, -⟩ := straight_window_data (θ := θ) hm hn N k hW.1
    ⟨by linarith [hW.2.1], by linarith [hW.2.2]⟩
  obtain ⟨-, hh', -, -⟩ := straight_window_data (θ := θ') hm hn N j hW'.1
    ⟨by linarith [hW'.2.1], by linarith [hW'.2.2]⟩
  rw [hh, hh', div_left_inj' two_pi_pos.ne'] at hhq
  have hs := arctan_injective hhq
  obtain ⟨hre, him⟩ := blendSquare_window hm hn N v k hW
  obtain ⟨hre', him'⟩ := blendSquare_window hm hn N v j hW'
  rw [hz, hre'] at hre
  rw [hz, him'] at him
  rw [hs] at hre him
  set p := strandPerm w k
  set p' := strandPerm w j
  set s := windowSlope (pushLine m n) 1 ((m : ℝ) - p'.val) (θ' - 2 * π)
  set T := slopeTurns w N s
  set K := √(1 + s ^ 2) with hKdef
  have hK : 0 < K := sqrt_pos.2 (by positivity)
  by_cases hpp : p = p'
  · have hkj : k = j := (strandPerm w).injective hpp
    subst hkj
    refine ⟨rfl, ?_⟩
    have hrpos : (0 : ℝ) < (m : ℝ) - p'.val := by
      have : (p'.val : ℝ) < m := by exact_mod_cast p'.2
      linarith
    have hden := half_le_sub hW'.1 (μ := 1) ⟨zero_le_one, le_rfl⟩ hn
    have ht : tan (θ - 2 * π) = tan (θ' - 2 * π) := by
      have e := hs
      simp only [s, hpp, windowSlope] at e
      rwa [div_left_inj' (by linarith), mul_right_inj' hrpos.ne'] at e
    have := congrArg arctan ht
    rw [arctan_tan (by linarith [hW.2.1]) (by linarith [hW.2.2, pi_pos]),
      arctan_tan (by linarith [hW'.2.1]) (by linarith [hW'.2.2, pi_pos])] at this
    linarith
  exfalso
  set A := ((m : ℝ) - p.val - pushLine m n) * K with hA
  set A' := ((m : ℝ) - p'.val - pushLine m n) * K with hA'
  set B := (turnedRadius n p T - pushLine m n) * K with hB
  set B' := (turnedRadius n p' T - pushLine m n) * K with hB'
  set Z := turnedHeight n p T with hZ
  set Z' := turnedHeight n p' T with hZ'
  have hd : (p'.val : ℝ) - p.val ≠ 0 := sub_ne_zero.2 fun e =>
    hpp (Fin.ext (by exact_mod_cast e.symm))
  have hpos : ∀ (q : Fin m), q.val < n → 0 ≤ ((m : ℝ) - q.val - pushLine m n) * K ∧
      0 ≤ (turnedRadius n q T - pushLine m n) * K := fun q hq => by
    have h1 := half_le_sub hq (μ := 1) ⟨zero_le_one, le_rfl⟩ hn
    have h2 := (turnedRadius_mem (m := m) hq T).1
    have h3 : pushLine m n = (m : ℝ) - n + 1 / 2 := rfl
    rw [one_mul] at h1
    exact ⟨mul_nonneg (by linarith) hK.le, mul_nonneg (by linarith) hK.le⟩
  obtain ⟨hA0, hB0⟩ := hpos p hW.1
  obtain ⟨hA0', hB0'⟩ := hpos p' hW'.1
  have hgA : 0 < 2 / ((A + 1) * (A' + 1)) := by positivity
  have hgB : 0 < 2 / ((B + 1) * (B' + 1)) := by positivity
  have eA := squashedRadius_sub hA0 hA0'
  have eB := squashedRadius_sub hB0 hB0'
  have hAd : A - A' = K * ((p'.val : ℝ) - p.val) := by simp only [hA, hA']; ring
  have hBd : B - B' = K * ((p'.val : ℝ) - p.val) * cos (2 * π * T) := by
    simp only [hB, hB', turnedRadius]; ring
  have hZd : Z - Z' = -(((p'.val : ℝ) - p.val) * sin (2 * π * T)) := by
    simp only [hZ, hZ', turnedHeight]; ring
  have hcos : cos (2 * π * T) = 0 := by
    by_contra hc
    refine convex_combination_ne_zero (x := ((A - 1) / (A + 1) - (A' - 1) / (A' + 1)) *
      cos (2 * π * T)) (y := (B - 1) / (B + 1) - (B' - 1) / (B' + 1)) ?_ hv.1 hv.2 ?_
    · rw [eA, eB, hAd, hBd]
      have : 0 < (K * ((p'.val : ℝ) - p.val) * cos (2 * π * T)) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hK.ne' hd) hc)
      calc (0 : ℝ) < 2 / ((A + 1) * (A' + 1)) * (2 / ((B + 1) * (B' + 1))) *
            (K * ((p'.val : ℝ) - p.val) * cos (2 * π * T)) ^ 2 := by positivity
        _ = _ := by ring
    · linear_combination (-2) * hre
  have hsin : sin (2 * π * T) ≠ 0 := fun h0 => by
    simpa [h0, hcos] using sin_sq_add_cos_sq (2 * π * T)
  refine convex_combination_ne_zero (x := ((A - 1) / (A + 1) - (A' - 1) / (A' + 1)) *
    sin (2 * π * T)) (y := -(2 * arctan Z / π) - -(2 * arctan Z' / π)) ?_ hv.1 hv.2 ?_
  · have hZZ : 0 < (arctan Z - arctan Z') * (Z - Z') := by
      rcases lt_trichotomy Z Z' with hlt | heq | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (arctan_strictMono hlt)) (sub_neg.2 hlt)
      · rw [heq, sub_self] at hZd
        exact absurd (neg_eq_zero.1 hZd.symm) (mul_ne_zero hd hsin)
      · exact mul_pos (sub_pos.2 (arctan_strictMono hgt)) (sub_pos.2 hgt)
    rw [eA, hAd]
    calc (0 : ℝ) < 2 / ((A + 1) * (A' + 1)) * K * (2 / π) *
          ((arctan Z - arctan Z') * (Z - Z')) := by positivity
      _ = _ := by rw [hZd]; ring
  · linear_combination (-2) * him

/-- The segments are smooth in both parameters. -/
theorem contDiff_twistBlend (hm : 0 < m) (hn : n ≤ m) (N : ℤ) (k : Fin m) :
    ContDiff ℝ ∞ fun y : ℝ × ℝ => twistBlend w n N y.1 k y.2 := by
  have hc := isConfLoop_straight (w := w) (n := n) hm hn 0
  have hS : ContDiff ℝ ∞ fun y : ℝ × ℝ => straightPoint w n k y.2 :=
    contDiff_cyl (((hc.contDiff_r k).prodMk (hc.contDiff_z k)).comp contDiff_snd) contDiff_snd
  have hW : ContDiff ℝ ∞ fun y : ℝ × ℝ => windowCurve w n N 1 k y.2 :=
    ContDiff.comp (g := fun y : ℝ × ℝ => windowCurve w n N y.1 k y.2)
      (f := fun y : ℝ × ℝ => ((1 : ℝ), y.2)) (contDiff_windowCurve hm hn N k)
      (contDiff_const.prodMk contDiff_snd)
  have key : ∀ {M : ℤ} {g : ℝ → ℝ}, IsPhase M g → ∀ {γ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ γ → (∀ y, γ y ∉ obstacle (pushLine m n) 0) →
      ContDiff ℝ ∞ fun y => annularTwist g (1 / 2) (pushMap (pushLine m n) 0 (γ y)) :=
    fun {M g} hg {γ} hγ hoff => contDiff_iff_contDiffAt.2 fun y => by
      have hP : ContDiffAt ℝ ∞ (fun y => pushMap (pushLine m n) 0 (γ y)) y :=
        ContDiffAt.comp (g := fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
            pushMap v.1.1 v.1.2 v.2) (f := fun y => ((pushLine m n, (0 : ℝ)), γ y)) y
          (contDiffAt_pushMap (hoff y)) (contDiff_const.prodMk hγ).contDiffAt
      exact ContDiffAt.comp (g := fun v : ℝ × EuclideanSpace ℝ (Fin 3) =>
          annularTwist g (1 / 2) v.2) (f := fun y => ((0 : ℝ), pushMap (pushLine m n) 0 (γ y))) y
        (contDiffAt_annularTwist (G := fun _ => g) (C := fun _ => 1 / 2)
          (hg.contDiff.comp contDiff_snd) (fun _ => hg) contDiff_const
          (off_axis_of_mem (pushMap_mem (hoff y)))) (contDiffAt_const.prodMk hP)
  exact ((contDiff_const.sub contDiff_fst).smul (key (isPhase_windowPhase w N) hS
    fun y => straightPoint_notMem hm hn k y.2)).add (contDiff_fst.smul
      (key (M := 0) (g := fun _ => 0) ⟨contDiff_const, fun _ => by simp⟩ hW
        fun y => windowCurve_notMem hm hn N 1 k y.2))

/-- **The segments are immersed**, if their last ends are. -/
theorem deriv_twistBlend_ne_zero (hm : 0 < m) (hn : n ≤ m) (N : ℤ) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hend : ∀ k θ, deriv (twistBlend w n N 1 k) θ ≠ 0) (k : Fin m)
    (θ : ℝ) : deriv (twistBlend w n N v k) θ ≠ 0 := by
  have hshift : ∀ v k θ, twistBlend w n N v k (θ + 2 * π) =
      twistBlend w n N v (strandPerm w k) θ := fun v k θ => by
    simp only [twistBlend, straightPoint_add_two_pi hm hn, windowCurve_add_two_pi hm hn]
  refine swept_deriv_ne_zero (hshift v) (fun k θ hθ => ?_) k θ
  obtain ⟨b1, b2, b3, b4, b5⟩ := straight_bounds hm w
  by_cases hcase : (strandPerm w k).val < n ∧ θ - 2 * π ∈ Ioo (straightLo w) (straightHi w)
  · intro h0
    set p := strandPerm w k
    set r := (m : ℝ) - p.val with hr
    have hd : HasDerivAt (twistBlend w n N v k) 0 θ := h0 ▸
      ((ContDiff.comp (g := fun y : ℝ × ℝ => twistBlend w n N y.1 k y.2)
        (f := fun x : ℝ => (v, x)) (contDiff_twistBlend hm hn N k)
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt
    have hcoord : ∀ i : Fin 3, HasDerivAt (fun x => twistBlend w n N v k x i) 0 θ := fun i => by
      have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ hd
      rwa [map_zero] at this
    have hplane : ∀ x, x - 2 * π ∈ Icc (straightLo w) (straightHi w) →
        0 < twistBlend w n N v k x 0 ∧ twistBlend w n N v k x 1 =
          windowSlope (pushLine m n) 1 r (x - 2 * π) * twistBlend w n N v k x 0 := fun x hx => by
      obtain ⟨-, hh, -, -⟩ := straight_window_data hm hn N k hcase.1 hx
      have hR : 0 < 3 / 2 + (blendSquare w n N v k x).re / 2 := by
        linarith [(abs_lt.1 (abs_blendSquare_lt (w := w) hm hn N hv k x).1).1]
      set s := windowSlope (pushLine m n) 1 r (x - 2 * π)
      have hc := cos_arctan_pos s
      have hang : 2 * π * (arctan s / (2 * π)) = arctan s := by field_simp
      rw [twistBlend_eq hm hn, hh]
      simp only [closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, hang]
      refine ⟨mul_pos hR hc, ?_⟩
      rw [show sin (arctan s) = s * cos (arctan s) by
        rw [sin_arctan, cos_arctan]; ring]
      ring
    have hφ : θ - 2 * π ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [hcase.2.1], by linarith [hcase.2.2, pi_pos]⟩
    have hcos := cos_pos_of_mem_Ioo hφ
    have hs : HasDerivAt (fun x => windowSlope (pushLine m n) 1 r (x - 2 * π))
        (r * (1 / cos (θ - 2 * π) ^ 2) / (r - 1 * pushLine m n)) θ :=
      (((hasDerivAt_tan hcos.ne').comp_sub_const θ (2 * π)).const_mul r).div_const _
    have hy : HasDerivAt (fun x => windowSlope (pushLine m n) 1 r (x - 2 * π) *
        twistBlend w n N v k x 0)
        (r * (1 / cos (θ - 2 * π) ^ 2) / (r - 1 * pushLine m n) *
          twistBlend w n N v k θ 0) θ := by
      simpa using hs.fun_mul (hcoord 0)
    have hy0 : HasDerivAt (fun x => windowSlope (pushLine m n) 1 r (x - 2 * π) *
        twistBlend w n N v k x 0) 0 θ := by
      refine (hcoord 1).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show straightLo w + 2 * π < θ by linarith [hcase.2.1])
        (show θ < straightHi w + 2 * π by linarith [hcase.2.2])] with x hx
      exact (hplane x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.symm
    refine (?_ : (0 : ℝ) < _).ne' (hy.unique hy0)
    have hden := half_le_sub hcase.1 (μ := 1) ⟨zero_le_one, le_rfl⟩ hn
    have hrpos : 0 < r := by
      have : (p.val : ℝ) < m := by exact_mod_cast p.2
      linarith
    exact mul_pos (div_pos (by positivity) (by linarith))
      (hplane θ ⟨by linarith [hcase.2.1], by linarith [hcase.2.2]⟩).1
  · suffices hev : twistBlend w n N v k =ᶠ[nhds θ] twistBlend w n N 1 k by
      rw [hev.deriv_eq]
      exact hend k θ
    set ε := min (windowLo w - straightLo w) (straightHi w - windowEnd w)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : ε ≤ windowLo w - straightLo w := min_le_left _ _
    have hε2 : ε ≤ straightHi w - windowEnd w := min_le_right _ _
    filter_upwards [Ioo_mem_nhds (show θ - ε < θ by linarith) (show θ < θ + ε by linarith)]
      with x hx
    obtain ⟨e1, hI⟩ := swept_eq_first_turn (hshift v) k x
    obtain ⟨e2, -⟩ := swept_eq_first_turn (hshift 1) k x
    rw [e1, e2]
    by_cases hint : ∃ i : ℤ, windowPhase w N (lineHeight (pushLine m n) (straightPoint w n
        ((strandPerm w ^ turns x) k) (x - turns x * (2 * π)))) = i
    · obtain ⟨i, hi⟩ := hint
      rw [twistBlend_eq hm hn, twistBlend_eq hm hn, blendSquare_of_phase hm hn N v _ hI hi,
        blendSquare_of_phase hm hn N 1 _ hI hi]
    push Not at hint
    obtain ⟨hp, hW⟩ := mem_window_of_phase hm hn N _ hI hint
    have hlt : |(turns x : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [hθ.1, hθ.2, hx.1, hx.2, hW.1, hW.2, pi_pos]
    have ht : turns x = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [ht, zpow_zero, Equiv.Perm.one_apply] at hp
    rw [ht, Int.cast_zero, zero_mul, sub_zero] at hW
    exact absurd ⟨hp, by linarith [hW.1, hx.2], by linarith [hW.2, hx.1]⟩ hcase

/-- **Turning before the push and turning in the window give annularly isotopic links.** -/
theorem annularIsotopic_windowBlend (hm : 0 < m) (hn : n ≤ m) {f : Fin l → Fin m}
    (hf : ∀ k, ∃! c, (strandPerm w).SameCycle (f c) k) (N : ℤ)
    {K₀ K₁ X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hK₀ : ∀ i t, K₀ i t = pushMap (pushLine m n) 0
      (straightPoint w n (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)))
    (hK₁ : ∀ i t, K₁ i t = pushMap (pushLine m n) 0
      (windowCurve w n N 1 (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)))
    (hX : ∀ i t, X i t = annularTwist (windowPhase w N) (1 / 2) (K₀ i t))
    (hY : ∀ i t, Y i t = annularTwist (fun _ => 0) (1 / 2) (K₁ i t)) :
    X.AnnularIsotopic Y := by
  set σ := strandPerm w
  have hshift : ∀ v k θ, twistBlend w n N v k (θ + 2 * π) = twistBlend w n N v (σ k) θ :=
    fun v k θ => by
      simp only [twistBlend, straightPoint_add_two_pi hm hn, windowCurve_add_two_pi hm hn, σ]
  have hY' : ∀ c, Y c = fun t => twistBlend w n N 1 (f c) (Function.minimalPeriod σ (f c) * t) :=
    fun c => funext fun t => by simp [twistBlend, hY, hK₁, σ]
  -- every slot is reached from a base slot
  have hend : ∀ k θ, deriv (twistBlend w n N 1 k) θ ≠ 0 := fun k θ h0 => by
    obtain ⟨c, ⟨j, hj⟩, -⟩ := hf k
    have hfun : (fun x => twistBlend w n N 1 (f c) (x + j * (2 * π))) = twistBlend w n N 1 k :=
      funext fun x => (swept_add_int (hshift 1) j (f c) x).trans (by rw [hj])
    rw [← hfun, deriv_comp_add_const] at h0
    have hper : (Function.minimalPeriod σ (f c) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (minimalPeriod_pos σ (f c)).ne'
    refine Y.deriv_ne_zero c ((θ + j * (2 * π)) / Function.minimalPeriod σ (f c)) ?_
    rw [hY' c, deriv_comp_mul_left, mul_div_cancel₀ _ hper, h0, smul_zero]
  have hφ : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hjoint : ∀ c, ContDiff ℝ ∞ fun p : ℝ × ℝ => twistBlend w n N (smoothTransition p.1) (f c)
      (Function.minimalPeriod σ (f c) * p.2) := fun c =>
    ContDiff.comp (g := fun y : ℝ × ℝ => twistBlend w n N y.1 (f c) y.2)
      (f := fun p : ℝ × ℝ => (smoothTransition p.1, (Function.minimalPeriod σ (f c) : ℝ) * p.2))
      (contDiff_twistBlend hm hn N (f c))
      ((smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  refine ⟨Equiv.refl _, fun u => Link.ofContDiff
      (fun c t => twistBlend w n N (smoothTransition u) (f c) (Function.minimalPeriod σ (f c) * t))
      (fun c => ContDiff.comp (g := fun p : ℝ × ℝ => twistBlend w n N (smoothTransition p.1) (f c)
        (Function.minimalPeriod σ (f c) * p.2)) (f := fun t : ℝ => (u, t)) (hjoint c)
          (contDiff_const.prodMk contDiff_id))
      (fun c => periodic_sweptCurve σ _ (hshift _) (f c))
      (fun c => deriv_sweptCurve_ne_zero σ _ (f c)
        (deriv_twistBlend_ne_zero hm hn N (hφ u) hend (f c)))
      (fun c c' s t => sweptCurve_eq_imp σ _ (twistBlend_eq_imp hm hn N (hφ u)) hf),
    fun c => Link.contMDiff_prod_iff_contDiff.2 (hjoint c), ?_, ?_,
    fun u c t => twistBlend_mem hm hn N (hφ u) _ _⟩
  · ext c t
    simp [Link.reindex, Link.sublink, twistBlend, hX, hK₀, σ]
  · ext c t
    simp [hY']

end FloerLinks.GrigsbyNi.Twisting
