/-
Square roots along an angle.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Square roots along an angle

For a number `s ≥ 0` the points `exp (i t) - s` run round the origin if `s < 1`, and not if `s > 1`.
So their square root changes its sign after a turn if `s < 1`, and repeats if `s > 1`.

## Main definition

* `FurtherProofs.SplitCircles.angleRoot t s`: the square root.

## Main results

* `FurtherProofs.SplitCircles.continuousAt_angleRoot`: it is continuous.
* `FurtherProofs.SplitCircles.sin_half_le_norm`,
  `FurtherProofs.SplitCircles.inv_sqrt_sin_half_le`: the distance from the origin.
-/

open Complex Filter Topology

noncomputable section

namespace FurtherProofs.SplitCircles

/-- A square root of `exp (i t) - s`. -/
def angleRoot (t s : ℝ) : ℂ :=
  if 1 < s then I * sqrt (s - exp (t * I)) else exp (t / 2 * I) * sqrt (1 - s * exp (-(t * I)))

variable {t s : ℝ}

private theorem sqrt_sq (z : ℂ) : sqrt z ^ 2 = z := cpow_nat_inv_pow z two_ne_zero

private theorem exp_half_sq (t : ℝ) : exp (t / 2 * I) ^ 2 = exp (t * I) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem half_root_sq (t s : ℝ) :
    (exp (t / 2 * I) * sqrt (1 - s * exp (-(t * I)))) ^ 2 = exp (t * I) - s := by
  rw [mul_pow, exp_half_sq, sqrt_sq, mul_sub, mul_one, mul_left_comm, ← exp_add, add_neg_cancel,
    exp_zero, mul_one]

private theorem root_sq (t s : ℝ) : (I * sqrt (s - exp (t * I))) ^ 2 = exp (t * I) - s := by
  rw [mul_pow, I_sq, sqrt_sq]
  ring

theorem angleRoot_sq (t s : ℝ) : angleRoot t s ^ 2 = exp (t * I) - s := by
  rw [angleRoot]
  split_ifs
  · exact root_sq t s
  · exact half_root_sq t s

/-- The square root repeats after a turn if the points do not run round the origin. -/
theorem angleRoot_add_of_lt (h : 1 < s) : angleRoot (t + 2 * Real.pi) s = angleRoot t s := by
  rw [angleRoot, angleRoot, if_pos h, if_pos h]
  push_cast
  rw [add_mul, exp_periodic]

/-- The square root changes its sign after a turn if the points run round the origin. -/
theorem angleRoot_add_of_le (h : s ≤ 1) : angleRoot (t + 2 * Real.pi) s = -angleRoot t s := by
  rw [angleRoot, angleRoot, if_neg h.not_gt, if_neg h.not_gt]
  have h1 : exp (((t + 2 * Real.pi : ℝ) : ℂ) / 2 * I) = -exp (t / 2 * I) := by
    rw [← exp_antiperiodic]
    congr 1
    push_cast
    ring
  have h2 : exp (-(((t + 2 * Real.pi : ℝ) : ℂ) * I)) = exp (-(t * I)) := by
    rw [← exp_periodic]
    congr 1
    push_cast
    ring
  rw [h1, h2, neg_mul]

private theorem re_sqrt_pos {z : ℂ} (h : z.im ≠ 0 ∨ 0 < z.re) : 0 < (sqrt z).re := by
  rw [sqrt, cpow_inv_two_re]
  refine Real.sqrt_pos.2 (half_pos ?_)
  obtain h | h := h
  · linarith [neg_abs_le z.re, abs_re_lt_norm.2 h]
  · linarith [norm_nonneg z]

/-- Both formulas agree between two turns. -/
private theorem root_eq (hs : 0 < s) (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    I * sqrt (s - exp (t * I)) = exp (t / 2 * I) * sqrt (1 - s * exp (-(t * I))) := by
  have hsin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [ht.2])
  have h1 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have h2 : Real.sin t ≠ 0 ∨ Real.cos t = -1 := by
    rcases eq_or_ne (Real.sin t) 0 with h | h
    · refine .inr ?_
      have h3 : Real.cos (t / 2) = 0 := by
        rw [h1] at h
        simpa [hsin.ne'] using h
      rw [← mul_div_cancel₀ t two_ne_zero, Real.cos_two_mul, h3]
      ring
    · exact .inl h
  set w : ℂ := s - exp (t * I)
  set w' : ℂ := 1 - s * exp (-(t * I))
  have hw : w.re = s - Real.cos t ∧ w.im = -Real.sin t := by
    simp [w, exp_re, exp_im]
  have hw' : w'.re = 1 - s * Real.cos t ∧ w'.im = s * Real.sin t := by
    simp [w', exp_re, exp_im]
  have h3 : 0 < (sqrt w).re := re_sqrt_pos (h2.imp (fun h => by rwa [hw.2, neg_ne_zero])
    fun h => by rw [hw.1, h]; linarith)
  have h4 : 0 < (sqrt w').re := re_sqrt_pos (h2.imp (fun h => by
    rw [hw'.2]; exact mul_ne_zero hs.ne' h) fun h => by rw [hw'.1, h]; linarith)
  have h5 : 0 ≤ Real.cos (t / 2) * (sqrt w').im := by
    rw [sqrt]
    rcases le_or_gt 0 (Real.cos (t / 2)) with h | h
    · have h6 : 0 ≤ w'.im := by rw [hw'.2, h1]; positivity
      rw [cpow_inv_two_im_eq_sqrt h6]
      positivity
    · have h6 : w'.im < 0 := by
        rw [hw'.2, h1]
        exact mul_neg_of_pos_of_neg hs (mul_neg_of_pos_of_neg (by linarith) h)
      rw [cpow_inv_two_im_eq_neg_sqrt h6, mul_neg, ← neg_mul]
      exact mul_nonneg (neg_nonneg.2 h.le) (Real.sqrt_nonneg _)
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 ((root_sq t s).trans (half_root_sq t s).symm)).resolve_right
    fun h => ?_
  have h6 := congrArg im h
  have h7 : (exp (t / 2 * I)).re = Real.cos (t / 2) ∧ (exp (t / 2 * I)).im = Real.sin (t / 2) := by
    rw [← ofReal_ofNat, ← ofReal_div]
    exact ⟨exp_ofReal_mul_I_re _, exp_ofReal_mul_I_im _⟩
  rw [neg_im, mul_im, mul_im, h7.1, h7.2, I_re, I_im, zero_mul, zero_add, one_mul] at h6
  linarith [mul_pos hsin h4]

private theorem continuousAt_sqrt_comp {f : ℝ × ℝ → ℂ} (hf : Continuous f) {p : ℝ × ℝ}
    (hp : 0 < (f p).re) : ContinuousAt (fun p => sqrt (f p)) p :=
  ContinuousAt.comp (g := sqrt) (f := f) (x := p) (continuousAt_cpow_const (.inl hp))
    hf.continuousAt

private theorem continuousAt_uncurry (hs : 0 ≤ s) (h : t ∈ Set.Ioo 0 (2 * Real.pi) ∨ s ≠ 1) :
    ContinuousAt (fun p : ℝ × ℝ => angleRoot p.1 p.2) (t, s) := by
  have h1 (hw : 0 < 1 - s * Real.cos t) : ContinuousAt
      (fun p : ℝ × ℝ => exp (p.1 / 2 * I) * sqrt (1 - p.2 * exp (-(p.1 * I)))) (t, s) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => exp (p.1 / 2 * I)).continuousAt.mul
      (continuousAt_sqrt_comp (by fun_prop) (by simpa [exp_re, exp_im] using hw))
  rcases lt_trichotomy s 1 with hs1 | rfl | hs1
  · refine (h1 (by nlinarith [Real.cos_le_one t])).congr ?_
    filter_upwards [continuousAt_snd.eventually_lt continuousAt_const hs1] with p hp
    exact (if_neg hp.not_gt).symm
  · have ht := h.resolve_right (· rfl)
    have h2 : Real.cos t < 1 := by
      rw [← mul_div_cancel₀ t two_ne_zero, Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq (t / 2), Real.sin_pos_of_pos_of_lt_pi (x := t / 2)
        (by linarith [ht.1]) (by linarith [ht.2])]
    refine (h1 (by linarith)).congr ?_
    filter_upwards [continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht),
      continuousAt_const.eventually_lt continuousAt_snd zero_lt_one] with p hp hp'
    rw [angleRoot]
    split_ifs
    · exact (root_eq hp' hp).symm
    · rfl
  · refine ContinuousAt.congr (f := fun p : ℝ × ℝ => I * sqrt (p.2 - exp (p.1 * I)))
      (continuousAt_const.mul (continuousAt_sqrt_comp (by fun_prop) ?_)) ?_
    · simpa [exp_re] using (Real.cos_le_one t).trans_lt hs1
    · filter_upwards [continuousAt_const.eventually_lt continuousAt_snd hs1] with p hp
      exact (if_pos hp).symm

/-- **The square root is continuous** off the origin. -/
theorem continuousAt_angleRoot {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h0 : 0 ≤ b x)
    (h : a x ∈ Set.Ioo 0 (2 * Real.pi) ∨ b x ≠ 1) :
    ContinuousAt (fun y => angleRoot (a y) (b y)) x :=
  ContinuousAt.comp (g := fun p : ℝ × ℝ => angleRoot p.1 p.2) (f := fun y => (a y, b y))
    (continuousAt_uncurry h0 h) (ha.prodMk hb)

/-- The distance of a point of the circle from the positive numbers. -/
theorem sin_half_le_norm (hs : 0 ≤ s) : Real.sin (t / 2) ≤ ‖exp (t * I) - s‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 : ‖exp (t * I) - s‖ ^ 2 = 1 - 2 * s * Real.cos t + s ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp [exp_re, exp_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [h1, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  have h2 := Real.neg_one_le_cos t
  have h3 := Real.cos_le_one t
  rcases le_or_gt 0 (Real.cos t) with h | h
  · nlinarith [sq_nonneg (s - Real.cos t)]
  · nlinarith [sq_nonneg s, mul_nonneg hs (neg_nonneg.2 h.le)]

/-- The points meet the origin only at the beginning of a turn, if `s = 1`. -/
theorem exp_sub_ne_zero (hs : 0 ≤ s) (h : t ∈ Set.Ioo 0 (2 * Real.pi) ∨ s ≠ 1) :
    exp (t * I) - s ≠ 0 := fun h0 => by
  obtain h | h := h
  · have h1 := sin_half_le_norm (t := t) hs
    rw [h0, norm_zero] at h1
    exact h1.not_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]))
  · have h1 := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_exp_ofReal_mul_I, norm_real, Real.norm_of_nonneg hs] at h1
    exact h h1.symm

/-- The sine of half an angle against the distances from the ends of the turn. -/
theorem inv_sqrt_sin_half_le (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    (√(Real.sin (t / 2)))⁻¹ ≤ 2 * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹) := by
  have h1 {a b : ℝ} (ha : 0 < a) (h : a / 4 ≤ b) : (√b)⁻¹ ≤ 2 * (√a)⁻¹ := by
    have h2 : √(a / 4) = √a / 2 := by
      rw [Real.sqrt_div ha.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [← div_eq_mul_inv, ← inv_div, ← h2]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt h)
  have h2 {a : ℝ} (ha : 0 < a) (h : a ≤ Real.pi) : a / 4 ≤ Real.sin (a / 2) := by
    refine le_trans ?_ (Real.mul_le_sin (half_pos ha).le (by linarith))
    rw [div_mul_div_comm, mul_comm 2, mul_div_mul_right _ _ two_ne_zero]
    exact div_le_div_of_nonneg_left ha.le Real.pi_pos Real.pi_le_four
  have h3 : 0 ≤ (√t)⁻¹ := by positivity
  have h4 : 0 ≤ (√(2 * Real.pi - t))⁻¹ := by positivity
  rcases le_total t Real.pi with h | h
  · linarith [h1 ht.1 (h2 ht.1 h)]
  · have h5 := h2 (a := 2 * Real.pi - t) (by linarith [ht.2]) (by linarith)
    rw [sub_div (2 * Real.pi) t 2, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi_sub] at h5
    linarith [h1 (by linarith [ht.2]) h5]

end FurtherProofs.SplitCircles
