/-
A plane projection of the torus knot `T(2, k)` whose outer strand can be cut by a line.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Algebra.Polynomial

/-!
# The plane curve of the symmetric position of `P(p, r, -p)`

For an odd number `k` let `ρ t = 2 + ε cos (k t / 2)` with `ε = 1 / (k + 2) ^ 2`.  The curve
`γ t = ρ t • (cos t, sin t)`, `0 ≤ t ≤ 4π`, winds twice around the origin and crosses itself at the
`k` angles `(2 j + 1) π / k`.  The vertical line through `γ ε` cuts off the short piece of its
outer strand about `t = 0`; the remaining arc lies strictly on one side of the line, the
horizontal coordinate has only non-degenerate critical points on it, and its inner strand near
`t = 2π` is seen from the line: a point of the arc at the same height is further away from it.

## Main results

* `Knot.PretzelRibbon.crossing_of_eq`: the double points.
* `Knot.PretzelRibbon.x_lt_level`, `Knot.PretzelRibbon.level_lt_x`: the side of the line.
* `Knot.PretzelRibbon.ddx_ne_zero`: non-degenerate critical points.
* `Knot.PretzelRibbon.x_lt_of_z_eq`: the inner strand near `t = 2π` is seen from the line.
* `Knot.PretzelRibbon.level_sub_x`, `Knot.PretzelRibbon.quotient_pos`: the distance from the line
  has two simple zeros as a function of `cos (t / 4)`.
-/

open Real Set
open scoped Polynomial

noncomputable section

namespace Knot.PretzelRibbon

variable {k : ℕ}

/-- The amplitude. -/
def eps (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2) ^ 2

/-- The distance from the origin. -/
def rho (k : ℕ) (t : ℝ) : ℝ := 2 + eps k * cos (k * t / 2)

/-- The derivative of the distance from the origin. -/
def drho (k : ℕ) (t : ℝ) : ℝ := -(eps k * (k / 2) * sin (k * t / 2))

/-- The second derivative of the distance from the origin. -/
def ddrho (k : ℕ) (t : ℝ) : ℝ := -(eps k * (k / 2) ^ 2 * cos (k * t / 2))

/-- The horizontal coordinate. -/
def x (k : ℕ) (t : ℝ) : ℝ := rho k t * cos t

/-- The vertical coordinate. -/
def z (k : ℕ) (t : ℝ) : ℝ := rho k t * sin t

/-- The derivative of the horizontal coordinate. -/
def dx (k : ℕ) (t : ℝ) : ℝ := drho k t * cos t - rho k t * sin t

/-- The derivative of the vertical coordinate. -/
def dz (k : ℕ) (t : ℝ) : ℝ := drho k t * sin t + rho k t * cos t

/-- The second derivative of the horizontal coordinate. -/
def ddx (k : ℕ) (t : ℝ) : ℝ := ddrho k t * cos t - 2 * drho k t * sin t - rho k t * cos t

/-- The position of the cutting line. -/
def level (k : ℕ) : ℝ := x k (eps k)

/-! ### Bounds -/

theorem eps_pos : 0 < eps k := by
  unfold eps
  positivity

theorem eps_le : eps k ≤ 1 / 4 := by
  unfold eps
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem eps_mul_le : eps k * k ≤ 1 / 8 := by
  unfold eps
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg ((k : ℝ) - 2)]

theorem eps_mul_sq_le : eps k * (k : ℝ) ^ 2 ≤ 1 := by
  unfold eps
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem eps_le_of_pos (hk : 0 < k) : eps k ≤ 1 / 9 := by
  unfold eps
  gcongr
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem abs_drho_le (t : ℝ) : |drho k t| ≤ 1 / 16 := by
  rw [drho, abs_neg, abs_mul, abs_of_nonneg (by have := eps_pos (k := k); positivity)]
  have h := abs_sin_le_one (k * t / 2)
  have h2 := eps_mul_le (k := k)
  have h3 : 0 ≤ eps k * (k / 2) := by have := eps_pos (k := k); positivity
  calc eps k * (k / 2) * |sin (k * t / 2)| ≤ eps k * (k / 2) * 1 := by gcongr
    _ ≤ 1 / 16 := by linarith

theorem abs_ddrho_le (t : ℝ) : |ddrho k t| ≤ 1 / 4 := by
  rw [ddrho, abs_neg, abs_mul, abs_of_nonneg (by have := eps_pos (k := k); positivity)]
  have h := abs_cos_le_one (k * t / 2)
  have h2 := eps_mul_sq_le (k := k)
  have h3 : 0 ≤ eps k * ((k : ℝ) / 2) ^ 2 := by have := eps_pos (k := k); positivity
  calc eps k * ((k : ℝ) / 2) ^ 2 * |cos (k * t / 2)| ≤ eps k * ((k : ℝ) / 2) ^ 2 * 1 := by gcongr
    _ = eps k * (k : ℝ) ^ 2 / 4 := by ring
    _ ≤ 1 / 4 := by linarith

theorem le_rho (hk : 0 < k) (t : ℝ) : 17 / 9 ≤ rho k t := by
  have h := neg_one_le_cos (k * t / 2)
  have h2 := eps_le_of_pos hk
  have h3 := eps_pos (k := k)
  unfold rho
  nlinarith

theorem rho_le (hk : 0 < k) (t : ℝ) : rho k t ≤ 19 / 9 := by
  have h := cos_le_one (k * t / 2)
  have h2 := eps_le_of_pos hk
  have h3 := eps_pos (k := k)
  unfold rho
  nlinarith

theorem rho_pos (hk : 0 < k) (t : ℝ) : 0 < rho k t := lt_of_lt_of_le (by norm_num) (le_rho hk t)

/-! ### Derivatives -/

theorem hasDerivAt_cos_mul_div (t : ℝ) :
    HasDerivAt (fun t => cos (k * t / 2)) (-(sin (k * t / 2) * (k / 2))) t := by
  have h : HasDerivAt (fun t : ℝ => (k : ℝ) * t / 2) (k / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).div_const 2
  refine h.cos.congr_deriv ?_
  ring

theorem hasDerivAt_rho (t : ℝ) : HasDerivAt (rho k) (drho k t) t := by
  refine (((hasDerivAt_cos_mul_div t).const_mul (eps k)).const_add 2).congr_deriv ?_
  rw [drho]
  ring

theorem hasDerivAt_drho (t : ℝ) : HasDerivAt (drho k) (ddrho k t) t := by
  have h : HasDerivAt (fun t : ℝ => (k : ℝ) * t / 2) (k / 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (k : ℝ)).div_const 2
  refine ((h.sin.const_mul (eps k * (k / 2))).fun_neg).congr_deriv ?_
  rw [ddrho]
  ring

theorem hasDerivAt_x (t : ℝ) : HasDerivAt (x k) (dx k t) t := by
  refine ((hasDerivAt_rho t).mul (hasDerivAt_cos t)).congr_deriv ?_
  rw [dx]
  ring

theorem hasDerivAt_z (t : ℝ) : HasDerivAt (z k) (dz k t) t := by
  refine ((hasDerivAt_rho t).mul (hasDerivAt_sin t)).congr_deriv ?_
  rw [dz]

theorem hasDerivAt_dx (t : ℝ) : HasDerivAt (dx k) (ddx k t) t := by
  refine (((hasDerivAt_drho t).fun_mul (hasDerivAt_cos t)).fun_sub
    ((hasDerivAt_rho t).fun_mul (hasDerivAt_sin t))).congr_deriv ?_
  rw [ddx]
  ring

/-- The velocity of the plane curve never vanishes. -/
theorem velocity_ne_zero (hk : 0 < k) (t : ℝ) : dx k t ≠ 0 ∨ dz k t ≠ 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  rw [not_not, dx] at h1
  rw [not_not, dz] at h2
  have h3 : rho k t = 0 := by
    linear_combination (-(sin t)) * h1 + cos t * h2 - rho k t * sin_sq_add_cos_sq t
  exact (rho_pos hk t).ne' h3

/-- Where the cosine is large the horizontal coordinate is strictly concave. -/
theorem ddx_neg (hk : 0 < k) {t : ℝ} (ht : 7 / 10 ≤ cos t) : ddx k t < 0 := by
  have h1 := abs_le.1 (abs_ddrho_le (k := k) t)
  have h2 := abs_le.1 (abs_drho_le (k := k) t)
  have h3 := le_rho hk t
  have h4 := cos_le_one t
  have h5 := sin_le_one t
  have h6 := neg_one_le_sin t
  unfold ddx
  nlinarith

/-- Where the cosine is large the vertical coordinate grows at rate above one. -/
theorem one_lt_dz (hk : 0 < k) {t : ℝ} (ht : 7 / 10 ≤ cos t) : 1 < dz k t := by
  have h2 := abs_le.1 (abs_drho_le (k := k) t)
  have h3 := le_rho hk t
  have h5 := sin_le_one t
  have h6 := neg_one_le_sin t
  unfold dz
  nlinarith

/-- The critical points of the horizontal coordinate are non-degenerate. -/
theorem ddx_ne_zero (hk : 0 < k) {t : ℝ} (h : dx k t = 0) : ddx k t ≠ 0 := by
  intro h0
  have h1 := abs_le.1 (abs_ddrho_le (k := k) t)
  have h2 := abs_le.1 (abs_drho_le (k := k) t)
  have h3 := le_rho hk t
  have hcos := abs_le.1 (abs_cos_le_one t)
  have hsin := abs_le.1 (abs_sin_le_one t)
  have hs : |sin t| ≤ 1 / 30 := by
    rw [abs_le]
    unfold dx at h
    constructor <;> nlinarith
  have hs' := abs_le.1 hs
  have hc : 99 / 100 ≤ |cos t| := by
    nlinarith [abs_nonneg (cos t), sq_abs (cos t), sin_sq_add_cos_sq t]
  unfold ddx at h0
  rcases le_or_gt 0 (cos t) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hc
    nlinarith
  · rw [abs_of_neg hneg] at hc
    nlinarith

/-! ### Symmetries -/

theorem rho_four_pi_sub (t : ℝ) : rho k (4 * π - t) = rho k t := by
  rw [rho, rho, show (k : ℝ) * (4 * π - t) / 2 = (k : ℕ) * (2 * π) - k * t / 2 by ring,
    cos_nat_mul_two_pi_sub]

theorem x_four_pi_sub (t : ℝ) : x k (4 * π - t) = x k t := by
  rw [x, x, rho_four_pi_sub, show 4 * π - t = (2 : ℕ) * (2 * π) - t by push_cast; ring,
    cos_nat_mul_two_pi_sub]

theorem z_four_pi_sub (t : ℝ) : z k (4 * π - t) = -z k t := by
  rw [z, z, rho_four_pi_sub, show 4 * π - t = (2 : ℕ) * (2 * π) - t by push_cast; ring,
    sin_nat_mul_two_pi_sub, mul_neg]

theorem rho_add_two_pi (hk : Odd k) (t : ℝ) :
    rho k (t + 2 * π) = 2 - eps k * cos (k * t / 2) := by
  rw [rho, show (k : ℝ) * (t + 2 * π) / 2 = k * t / 2 + (k : ℕ) * π by ring, cos_add_nat_mul_pi,
    hk.neg_one_pow]
  ring

/-! ### Where the cosine is large -/

theorem seven_tenths_le_cos {t : ℝ} (h : |t| ≤ π / 4) : 7 / 10 ≤ cos t := by
  rw [← cos_abs t]
  refine le_trans ?_ (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [pi_pos]) h)
  rw [cos_pi_div_four]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem seven_tenths_le_cos_two_pi {t : ℝ} (h : |t - 2 * π| ≤ π / 4) : 7 / 10 ≤ cos t := by
  rw [← cos_sub_two_pi]
  exact seven_tenths_le_cos h

/-- The parameters in `[0, 4π]` with cosine at least `4/5` lie near `0`, `2π` and `4π`. -/
theorem mem_windows {t : ℝ} (h0 : 0 ≤ t) (h4 : t ≤ 4 * π) (h : 4 / 5 ≤ cos t) :
    t ≤ π / 4 ∨ |t - 2 * π| ≤ π / 4 ∨ 4 * π - π / 4 ≤ t := by
  have hpi := pi_pos
  have key : ∀ s, 0 ≤ s → s ≤ π → 4 / 5 ≤ cos s → s ≤ π / 4 := by
    intro s hs hs' hc
    by_contra hlt
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) hs' (le_of_not_ge hlt)
    rw [cos_pi_div_four] at this
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rcases le_or_gt t π with h1 | h1
  · exact Or.inl (key t h0 h1 h)
  rcases le_or_gt t (3 * π) with h2 | h2
  · refine Or.inr (Or.inl ?_)
    rw [← cos_sub_two_pi, ← cos_abs] at h
    exact key _ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩) h
  · refine Or.inr (Or.inr ?_)
    rw [show t = (2 : ℕ) * (2 * π) - (4 * π - t) by push_cast; ring, cos_nat_mul_two_pi_sub] at h
    linarith [key _ (by linarith) (by linarith) h]

/-- Where the cosine is small the curve is left of `17/10`. -/
theorem x_le_of_cos_lt (hk : 0 < k) {t : ℝ} (h : cos t < 4 / 5) : x k t ≤ 17 / 10 := by
  have h1 := le_rho hk t
  have h2 := rho_le hk t
  unfold x
  nlinarith

/-- The horizontal coordinate decreases on `[0, π/4]`. -/
theorem strictAntiOn_x (hk : 0 < k) : StrictAntiOn (x k) (Icc 0 (π / 4)) := by
  have hd : StrictAntiOn (dx k) (Icc 0 (π / 4)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (hasDerivAt_dx t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_dx t).deriv]
    exact ddx_neg hk (seven_tenths_le_cos (abs_le.2 ⟨by linarith [ht.1, pi_pos], ht.2.le⟩))
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ => (hasDerivAt_x t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_x t).deriv]
  have h0 := hd (left_mem_Icc.2 (by linarith [pi_pos])) (Ioo_subset_Icc_self ht) ht.1
  simpa [dx, drho] using h0

/-- The vertical coordinate increases on `[0, π/4]`. -/
theorem le_z_of_mem (hk : 0 < k) {t : ℝ} (ht : t ∈ Icc 0 (π / 4)) : t ≤ z k t := by
  have hm : MonotoneOn (fun t => z k t - t) (Icc 0 (π / 4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => dz k t - 1) (convex_Icc _ _)
      (fun t _ => ((hasDerivAt_z t).continuousAt.sub continuousAt_id).continuousWithinAt)
      (fun t _ => ((hasDerivAt_z t).sub (hasDerivAt_id t)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have := one_lt_dz hk (seven_tenths_le_cos (t := t)
      (abs_le.2 ⟨by linarith [ht.1, pi_pos], ht.2.le⟩))
    linarith
  have := hm (left_mem_Icc.2 (by linarith [pi_pos])) ht ht.1
  simpa [z] using this

/-- The vertical coordinate increases strictly near `2π`. -/
theorem strictMonoOn_z (hk : 0 < k) :
    StrictMonoOn (z k) (Icc (2 * π - π / 4) (2 * π + π / 4)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hasDerivAt_z t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_z t).deriv]
  exact lt_trans one_pos (one_lt_dz hk (seven_tenths_le_cos_two_pi
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)))

theorem z_two_pi : z k (2 * π) = 0 := by
  simp [z]

/-- Near `2π` the vertical coordinate grows faster than the parameter. -/
theorem strictMonoOn_z_sub_id (hk : 0 < k) :
    StrictMonoOn (fun t => z k t - t) (Icc (2 * π - π / 4) (2 * π + π / 4)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t => dz k t - 1) (convex_Icc _ _)
    (fun t _ => ((hasDerivAt_z t).continuousAt.sub continuousAt_id).continuousWithinAt)
    (fun t _ => ((hasDerivAt_z t).sub (hasDerivAt_id t)).hasDerivWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have := one_lt_dz hk (seven_tenths_le_cos_two_pi (t := t)
    (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  linarith

/-- Near `2π` the vertical coordinate is at least the distance from `2π`. -/
theorem abs_sub_le_abs_z (hk : 0 < k) {t : ℝ} (ht : |t - 2 * π| ≤ π / 4) :
    |t - 2 * π| ≤ |z k t| := by
  have hI : Icc (2 * π - π / 4) (2 * π + π / 4) =
      {t | |t - 2 * π| ≤ π / 4} := by
    ext s
    simp only [mem_Icc, mem_ofPred_eq, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hm := (strictMonoOn_z_sub_id hk).monotoneOn
  have hc : 2 * π ∈ Icc (2 * π - π / 4) (2 * π + π / 4) :=
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have ht' : t ∈ Icc (2 * π - π / 4) (2 * π + π / 4) := by rw [hI]; exact ht
  rcases le_total t (2 * π) with h | h
  · have := hm ht' hc h
    simp only [z_two_pi] at this
    rw [abs_of_nonpos (sub_nonpos.2 h), abs_of_nonpos (by linarith)]
    linarith
  · have := hm hc ht' h
    simp only [z_two_pi] at this
    rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (by linarith)]
    linarith

/-- The vertical coordinate near `2π` is at most three times the distance from `2π`. -/
theorem abs_z_le (hk : 0 < k) (t : ℝ) : |z k t| ≤ 19 / 9 * |t - 2 * π| := by
  rw [z, abs_mul, abs_of_pos (rho_pos hk t), ← sin_sub_two_pi]
  exact mul_le_mul (rho_le hk t) abs_sin_le_abs (abs_nonneg _) (by norm_num)

/-! ### The cutting line -/

theorem eps_lt_pi_div_four (hk : 0 < k) : eps k < π / 4 := by
  linarith [eps_le_of_pos hk, two_le_pi]

theorem two_lt_level (hk : 0 < k) : 2 < level k := by
  have he := eps_pos (k := k)
  have he' := eps_le_of_pos hk
  have hk' := eps_mul_le (k := k)
  have h1 : 1 - (k * eps k / 2) ^ 2 / 2 ≤ cos (k * eps k / 2) := one_sub_sq_div_two_le_cos
  have h2 : 1 - eps k ^ 2 / 2 ≤ cos (eps k) := one_sub_sq_div_two_le_cos
  have h3 : 0 ≤ (k : ℝ) * eps k := by positivity
  have h4 : 127 / 128 ≤ cos (k * eps k / 2) := by nlinarith
  have h5 : 2 + 127 / 128 * eps k ≤ rho k (eps k) := by
    unfold rho
    nlinarith
  have h6 : 0 ≤ 1 - eps k ^ 2 / 2 := by nlinarith
  unfold level x
  nlinarith [mul_le_mul h5 h2 h6 (rho_pos hk _).le]

/-- Beyond the cut the outer strand is right of the line. -/
theorem level_lt_x (hk : 0 < k) {t : ℝ} (h0 : 0 ≤ t) (ht : t < eps k) : level k < x k t :=
  strictAntiOn_x hk ⟨h0, by linarith [eps_lt_pi_div_four hk]⟩
    ⟨eps_pos.le, (eps_lt_pi_div_four hk).le⟩ ht

/-- The inner strand near `2π` stays left of `2`. -/
theorem x_le_two (hk : Odd k) {t : ℝ} (ht : |t - 2 * π| ≤ π / 4) : x k t ≤ 2 := by
  have hk0 := hk.pos
  have hc : ConcaveOn ℝ (Icc (2 * π - π / 4) (2 * π + π / 4)) (x k) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := dx k) (f'' := ddx k) (convex_Icc _ _)
      (fun t _ => (hasDerivAt_x t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_x t).hasDerivWithinAt)
      (fun t _ => (hasDerivAt_dx t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    exact (ddx_neg hk0 (seven_tenths_le_cos_two_pi
      (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))).le
  have hI : ∀ s, |s - 2 * π| ≤ π / 4 → s ∈ Icc (2 * π - π / 4) (2 * π + π / 4) := fun s hs =>
    ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  have hsym : x k (4 * π - t) = x k t := x_four_pi_sub t
  have ht' : |4 * π - t - 2 * π| ≤ π / 4 := by
    rw [show 4 * π - t - 2 * π = -(t - 2 * π) by ring, abs_neg]
    exact ht
  have h := hc.2 (hI t ht) (hI _ ht') (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, hsym] at h
  rw [show (1 : ℝ) / 2 * t + 1 / 2 * (4 * π - t) = 2 * π by ring] at h
  have h2 : x k (2 * π) ≤ 2 := by
    rw [x, cos_two_pi, mul_one, show 2 * π = 0 + 2 * π by ring, rho_add_two_pi hk]
    simp [eps_pos.le]
  linarith

/-- The arc between the cuts is left of the line. -/
theorem x_lt_level (hk : Odd k) {t : ℝ} (h0 : eps k < t) (h4 : t < 4 * π - eps k) :
    x k t < level k := by
  have hk0 := hk.pos
  have hl := two_lt_level hk0
  have he := eps_pos (k := k)
  rcases lt_or_ge (cos t) (4 / 5) with h | h
  · linarith [x_le_of_cos_lt hk0 h]
  rcases mem_windows (by linarith) (by linarith) h with h1 | h1 | h1
  · exact strictAntiOn_x hk0 ⟨he.le, (eps_lt_pi_div_four hk0).le⟩ ⟨by linarith, h1⟩ h0
  · linarith [x_le_two hk h1]
  · rw [← x_four_pi_sub]
    exact strictAntiOn_x hk0 ⟨he.le, (eps_lt_pi_div_four hk0).le⟩
      ⟨by linarith, by linarith⟩ (by linarith)

/-- The inner strand near `2π` is seen from the line: another point of the arc at the same height
is further to the left. -/
theorem x_lt_of_z_eq (hk : Odd k) {t t' : ℝ} (ht : |t - 2 * π| ≤ eps k / 4)
    (h0 : eps k ≤ t') (h4 : t' ≤ 4 * π - eps k) (hz : z k t' = z k t) (hne : t' ≠ t) :
    x k t' < x k t := by
  have hk0 := hk.pos
  have he := eps_pos (k := k)
  have he' := eps_lt_pi_div_four hk0
  have hwin : |t - 2 * π| ≤ π / 4 := by linarith
  have hzt : |z k t| < eps k := by
    linarith [abs_z_le hk0 t, abs_nonneg (t - 2 * π)]
  have hx : 18 / 10 ≤ x k t := by
    have h1 : 1 - (t - 2 * π) ^ 2 / 2 ≤ cos (t - 2 * π) := one_sub_sq_div_two_le_cos
    rw [cos_sub_two_pi] at h1
    have h2 := le_rho hk0 t
    have h3 : (t - 2 * π) ^ 2 ≤ (1 / 36) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [eps_le_of_pos hk0]) 2
    unfold x
    nlinarith
  rcases lt_or_ge (cos t') (4 / 5) with h | h
  · linarith [x_le_of_cos_lt hk0 h]
  exfalso
  rcases mem_windows (by linarith) (by linarith) h with h1 | h1 | h1
  · have := le_z_of_mem hk0 ⟨by linarith, h1⟩
    rw [hz] at this
    linarith [le_abs_self (z k t)]
  · refine hne ((strictMonoOn_z hk0).injOn ?_ ?_ hz)
    · exact ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
    · exact ⟨by linarith [(abs_le.1 hwin).1], by linarith [(abs_le.1 hwin).2]⟩
  · have := le_z_of_mem hk0 (t := 4 * π - t') ⟨by linarith, by linarith⟩
    rw [z_four_pi_sub, hz] at this
    linarith [neg_le_abs (z k t)]

/-! ### Double points -/

/-- The angle of the `j`-th crossing. -/
def crossAngle (k : ℕ) (j : ℤ) : ℝ := (2 * j + 1) * π / k

/-- **The double points**: two parameters of the arc with one image are equal or are the two
passages through one of the `k` crossings. -/
theorem crossing_of_eq (hk : Odd k) {t t' : ℝ} (ht : t ∈ Icc (eps k) (4 * π - eps k))
    (ht' : t' ∈ Icc (eps k) (4 * π - eps k)) (hx : x k t = x k t') (hz : z k t = z k t')
    (hle : t ≤ t') :
    t' = t ∨ ∃ j : ℕ, j < k ∧ t = crossAngle k j ∧ t' = crossAngle k j + 2 * π := by
  have hk0 := hk.pos
  have he := eps_pos (k := k)
  have hr : rho k t = rho k t' := by
    have h1 : rho k t ^ 2 = x k t ^ 2 + z k t ^ 2 := by
      rw [x, z]
      linear_combination (-(rho k t ^ 2)) * sin_sq_add_cos_sq t
    have h2 : rho k t' ^ 2 = x k t' ^ 2 + z k t' ^ 2 := by
      rw [x, z]
      linear_combination (-(rho k t' ^ 2)) * sin_sq_add_cos_sq t'
    rw [hx, hz, ← h2] at h1
    exact (sq_eq_sq₀ (rho_pos hk0 t).le (rho_pos hk0 t').le).1 h1
  have hpos := (rho_pos hk0 t').ne'
  rw [x, x, hr] at hx
  rw [z, z, hr] at hz
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) * (2 * π) = t' - t := by
    refine (cos_eq_one_iff _).1 ?_
    rw [cos_sub, ← mul_left_cancel₀ hpos hx, ← mul_left_cancel₀ hpos hz]
    nlinarith [sin_sq_add_cos_sq t]
  have hpi := pi_pos
  have hn0 : 0 ≤ n := by
    by_contra hlt
    have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hlt)
    nlinarith
  have hn2 : n < 2 := by
    by_contra hlt
    have : (2 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hlt
    nlinarith [ht.1, ht'.2]
  interval_cases n
  · exact Or.inl (by push_cast at hn; linarith)
  · refine Or.inr ?_
    push_cast at hn
    have ht'eq : t' = t + 2 * π := by linarith
    rw [ht'eq, rho_add_two_pi hk, rho] at hr
    have hc : cos (k * t / 2) = 0 := by
      have : eps k * cos (k * t / 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left he.ne'
    obtain ⟨j, hj⟩ := cos_eq_zero_iff.1 hc
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
    have htj : t = crossAngle k j := by
      rw [crossAngle, eq_div_iff hkr.ne']
      linarith
    have hj0 : 0 ≤ j := by
      by_contra hlt
      have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hlt)
      have : t ≤ 0 := by
        rw [htj, crossAngle]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpi.le)
          hkr.le
      linarith [ht.1]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    refine ⟨i, ?_, htj, by rw [ht'eq, htj]⟩
    by_contra hlt
    have : (k : ℝ) ≤ i := by exact_mod_cast not_lt.1 hlt
    have : 2 * π ≤ t := by
      rw [htj, crossAngle, le_div_iff₀ hkr]
      push_cast
      nlinarith
    linarith [ht'.2, ht.1]

/-! ### The distance from the line as a polynomial -/

/-- The horizontal coordinate as a polynomial in `cos (t / 2)`. -/
def xPoly (k : ℕ) : Polynomial ℝ :=
  (Polynomial.C 2 + Polynomial.C (eps k) * Polynomial.Chebyshev.T ℝ k) *
    (Polynomial.C 2 * Polynomial.X ^ 2 - 1)

theorem eval_xPoly (t : ℝ) : (xPoly k).eval (cos (t / 2)) = x k t := by
  have h1 : (Polynomial.Chebyshev.T ℝ k).eval (cos (t / 2)) = cos (k * t / 2) := by
    rw [Polynomial.Chebyshev.T_real_cos]
    push_cast
    ring_nf
  have h2 : 2 * cos (t / 2) ^ 2 - 1 = cos t := by
    rw [← cos_two_mul]
    ring_nf
  simp only [xPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, h1, h2]
  rfl

/-- The value of `cos (t / 2)` at the first cut. -/
def cutCos (k : ℕ) : ℝ := cos (eps k / 2)

/-- The quotient of the distance from the line by `cos (ε / 2) - cos (t / 2)`. -/
def quotient (k : ℕ) (v : ℝ) : ℝ :=
  ((xPoly k) /ₘ (Polynomial.X - Polynomial.C (cutCos k))).eval v

theorem level_sub_eval (v : ℝ) :
    level k - (xPoly k).eval v = (cutCos k - v) * quotient k v := by
  have h := congrArg (Polynomial.eval v)
    (Polynomial.modByMonic_add_div (xPoly k) (Polynomial.X - Polynomial.C (cutCos k)))
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at h
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X] at h
  rw [← h, quotient, level, ← eval_xPoly, ← cutCos]
  ring

/-- The distance from the line along the curve. -/
theorem level_sub_x (t : ℝ) :
    level k - x k t = (cutCos k - cos (t / 2)) * quotient k (cos (t / 2)) := by
  rw [← eval_xPoly, level_sub_eval]

/-- The quotient is positive, so the two cuts are simple zeros of the distance from the line. -/
theorem quotient_pos (hk : Odd k) {v : ℝ} (h1 : -1 ≤ v) (h2 : v ≤ 1) : 0 < quotient k v := by
  have hk0 := hk.pos
  have he := eps_pos (k := k)
  have he' := eps_lt_pi_div_four hk0
  set t := 2 * arccos v with ht
  have hv : cos (t / 2) = v := by
    rw [show t / 2 = arccos v by rw [ht]; ring, cos_arccos h1 h2]
  have ht0 : 0 ≤ t := by linarith [arccos_nonneg v]
  have ht2 : t ≤ 2 * π := by linarith [arccos_le_pi v]
  have h := level_sub_x (k := k) t
  rw [hv] at h
  rcases lt_trichotomy t (eps k) with hlt | heq | hgt
  · have hx := level_lt_x hk0 ht0 hlt
    have hvlt : cutCos k < v := by
      rw [cutCos, ← hv]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)
    nlinarith
  · -- at the cut the derivative decides
    have hv0 : v = cutCos k := by rw [cutCos, ← hv, heq]
    have hd1 : HasDerivAt (fun s => level k - x k s) (-dx k t) t :=
      (hasDerivAt_x t).const_sub (level k)
    have hc : HasDerivAt (fun s : ℝ => cos (s / 2)) (-sin (t / 2) * (1 / 2)) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const 2).cos
    have hq : HasDerivAt (fun s => quotient k (cos (s / 2)))
        ((((xPoly k) /ₘ (Polynomial.X - Polynomial.C (cutCos k))).derivative.eval (cos (t / 2))) *
          (-sin (t / 2) * (1 / 2))) t :=
      (Polynomial.hasDerivAt _ _).comp t hc
    have hd2 := (hc.const_sub (cutCos k)).fun_mul hq
    rw [hv, hv0, sub_self, zero_mul, add_zero] at hd2
    have hu := hd1.unique (hd2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => level_sub_x s))
    have hdx : dx k t < 0 := by
      have hanti : StrictAntiOn (dx k) (Icc 0 (π / 4)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun t _ => (hasDerivAt_dx t).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [(hasDerivAt_dx s).deriv]
        exact ddx_neg hk0 (seven_tenths_le_cos (abs_le.2 ⟨by linarith [hs.1, pi_pos], hs.2.le⟩))
      have := hanti (left_mem_Icc.2 (by linarith [pi_pos])) ⟨ht0, by linarith⟩ (by linarith)
      simpa [dx, drho] using this
    have hsin : 0 < sin (t / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    rw [hv0]
    nlinarith
  · have hx := x_lt_level hk hgt (by linarith [pi_pos])
    have hvlt : v < cutCos k := by
      rw [cutCos, ← hv]
      exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    nlinarith

end Knot.PretzelRibbon

end
