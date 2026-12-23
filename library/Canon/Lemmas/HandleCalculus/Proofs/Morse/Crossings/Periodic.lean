/-
Periodic cut-offs and a reparametrisation of the circle.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Periodic cut-offs

## Main definitions and results

* `HandleCalculus.Cerf.bump`: `1` on `[-1, 1]`, `0` off `(-√2, √2)`.
* `HandleCalculus.Cerf.periodize`: the periodic function equal to a given one of small support.
* `HandleCalculus.Cerf.circleSqueeze`: a reparametrisation of the circle of slope `η` on `[-1, 1]`.
-/

noncomputable section

open Set Filter Function Real
open scoped ContDiff Topology

namespace HandleCalculus.Cerf

/-- A cut-off of the line: `1` on `[-1, 1]`, `0` for `2 ≤ x²`. -/
def bump (x : ℝ) : ℝ := smoothTransition (2 - x ^ 2)

/-- It is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- It is `1` on `[-1, 1]`. -/
theorem bump_eq_one {x : ℝ} (h : |x| ≤ 1) : bump x = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs x, abs_nonneg x])

/-- It vanishes for `3/2 ≤ |x|`. -/
theorem bump_eq_zero {x : ℝ} (h : 3 / 2 ≤ |x|) : bump x = 0 :=
  smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

/-- It takes values in the unit interval. -/
theorem bump_mem_Icc (x : ℝ) : bump x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- It falls away from the origin. -/
theorem mul_deriv_bump_nonpos (x : ℝ) : x * deriv bump x ≤ 0 := by
  have hd : HasDerivAt bump (deriv smoothTransition (2 - x ^ 2) * -(2 * x)) x := by
    have h := ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      (2 - x ^ 2)).hasDerivAt
    refine h.comp x ?_
    simpa using ((hasDerivAt_id x).pow 2).const_sub 2
  rw [hd.deriv]
  have hm : Monotone smoothTransition := smoothTransition.monotone
  nlinarith [hm.deriv_nonneg (x := 2 - x ^ 2), mul_self_nonneg x,
    mul_nonneg (hm.deriv_nonneg (x := 2 - x ^ 2)) (mul_self_nonneg x)]

/-- The product of the derivative with the variable is bounded. -/
theorem exists_bound_deriv_bump : ∃ C, ∀ x, |x * deriv bump x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (continuous_id.mul (contDiff_bump.continuous_deriv (by simp))).continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · exact (hC x hx).trans (le_max_left _ _)
  · have h : bump =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      refine bump_eq_zero (le_of_lt (lt_of_not_ge fun hle => hy ?_))
      exact ⟨by linarith [(abs_le.1 hle).1], by linarith [(abs_le.1 hle).2]⟩
    rw [h.deriv_eq, deriv_const, mul_zero, abs_zero]
    exact le_max_right _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The function of period `2π` in the first variable which is `f` on `(-π, π]`. -/
def periodize (f : ℝ × ℂ → E) (q : ℝ × ℂ) : E := f (toIocMod two_pi_pos (-π) q.1, q.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- It is periodic. -/
theorem periodize_add (f : ℝ × ℂ → E) (t : ℝ) (w : ℂ) :
    periodize f (t + 2 * π, w) = periodize f (t, w) := by
  simp only [periodize, toIocMod_add_right]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- On `(-π, π]`, moved by periods, it is `f`. -/
theorem periodize_eq (f : ℝ × ℂ → E) {t : ℝ} (n : ℤ) (h : t ∈ Ioc (-π) π) (w : ℂ) :
    periodize f (t + n * (2 * π), w) = f (t, w) := by
  have e : toIocMod two_pi_pos (-π) (t + n * (2 * π)) = t := by
    rw [← zsmul_eq_mul, toIocMod_add_zsmul, (toIocMod_eq_self _).2]
    rwa [show -π + 2 * π = π by ring]
  rw [periodize, e]

/-- Every number differs from one in `(-π, π]` by a multiple of the period. -/
theorem exists_eq_add_int (u : ℝ) : ∃ (t : ℝ) (n : ℤ), t ∈ Ioc (-π) π ∧ u = t + n * (2 * π) := by
  refine ⟨toIocMod two_pi_pos (-π) u, toIocDiv two_pi_pos (-π) u, ?_, ?_⟩
  · have := toIocMod_mem_Ioc two_pi_pos (-π) u
    rwa [show -π + 2 * π = π by ring] at this
  · rw [← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]

/-- Near an odd multiple of `π` the representatives in `(-π, π]` are near `±π`. -/
theorem le_abs_of_dist_lt {t d : ℝ} {n n' : ℤ} (ht : t ∈ Ioc (-π) π)
    (h : |t + n' * (2 * π) - (π + n * (2 * π))| < d) : π - d ≤ |t| := by
  rw [abs_lt] at h
  rcases lt_trichotomy n' n with hn | rfl | hn
  · have hc : (n' : ℝ) + 1 ≤ n := by exact_mod_cast hn
    nlinarith [pi_pos, ht.2, abs_nonneg t, mul_le_mul_of_nonneg_right hc two_pi_pos.le]
  · exact le_abs.2 (Or.inl (by linarith))
  · have hc : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hn
    exact le_abs.2 (Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc two_pi_pos.le]))

/-- A smooth function supported in a window shorter than the period has a smooth periodization. -/
theorem contDiff_periodize {f : ℝ × ℂ → E} (hf : ContDiff ℝ ∞ f) {η : ℝ} (hη : η < π)
    (hsupp : ∀ t w, η ≤ |t| → f (t, w) = 0) : ContDiff ℝ ∞ (periodize f) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  obtain ⟨t, n, ht, hq⟩ := exists_eq_add_int q.1
  rcases lt_or_eq_of_le ht.2 with h | h
  · have he : periodize f =ᶠ[𝓝 q] fun p => f (p.1 - n * (2 * π), p.2) := by
      filter_upwards [(continuous_fst.sub continuous_const).continuousAt.preimage_mem_nhds
        (show Ioo (-π) π ∈ 𝓝 (q.1 - n * (2 * π)) from
          Ioo_mem_nhds (by linarith [ht.1]) (by linarith))] with p hp
      exact (congrArg (periodize f) (Prod.ext (sub_add_cancel _ _).symm rfl : p =
        (p.1 - n * (2 * π) + n * (2 * π), p.2))).trans (periodize_eq f n (Ioo_subset_Ioc_self hp) p.2)
    exact (hf.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)).contDiffAt
      |>.congr_of_eventuallyEq he
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds q.1 (show 0 < π - η by linarith))] with p hp
    obtain ⟨t', n', ht', hp'⟩ := exists_eq_add_int p.1
    rw [show p = (t' + n' * (2 * π), p.2) from Prod.ext hp' rfl, periodize_eq f n' ht']
    refine hsupp _ _ (le_of_eq_of_le (sub_sub_cancel π η).symm
      (le_abs_of_dist_lt ht' (n := n) (n' := n') ?_))
    have hd : |p.1 - q.1| < π - η := hp
    rwa [hp', hq, h] at hd

/-- The reparametrisation of the circle which has slope `η` on `[-1, 1]`. -/
def circleSqueeze (η s : ℝ) : ℝ := s - (1 - η) * periodize (fun q => q.1 * bump q.1) (s, 0)

/-- It is smooth in both variables. -/
theorem contDiff_circleSqueeze : ContDiff ℝ ∞ fun p : ℝ × ℝ => circleSqueeze p.1 p.2 := by
  have h : ContDiff ℝ ∞ (periodize fun q : ℝ × ℂ => q.1 * bump q.1) :=
    contDiff_periodize (contDiff_fst.mul (contDiff_bump.comp contDiff_fst))
      (show (3 / 2 : ℝ) < π by linarith [pi_gt_three])
      fun t w ht => by rw [bump_eq_zero ht, mul_zero]
  exact contDiff_snd.sub ((contDiff_const.sub contDiff_fst).mul
    (h.comp (contDiff_snd.prodMk contDiff_const)))

/-- It commutes with the period. -/
theorem circleSqueeze_add (η s : ℝ) : circleSqueeze η (s + 2 * π) = circleSqueeze η s + 2 * π := by
  rw [circleSqueeze, circleSqueeze, periodize_add]
  ring

/-- On `[-1, 1]` and its translates it has slope `η`. -/
theorem circleSqueeze_eq (η : ℝ) (n : ℤ) {s : ℝ} (hs : |s| ≤ 1) :
    circleSqueeze η (s + n * (2 * π)) = η * s + n * (2 * π) := by
  rw [circleSqueeze, periodize_eq _ n ⟨by linarith [(abs_le.1 hs).1, pi_gt_three],
    by linarith [(abs_le.1 hs).2, pi_gt_three]⟩, bump_eq_one hs]
  ring

/-- For positive slope it is strictly increasing, with positive derivative. -/
theorem deriv_circleSqueeze_pos {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (s : ℝ) :
    0 < deriv (circleSqueeze η) s := by
  set h : ℝ → ℝ := fun x => periodize (fun q : ℝ × ℂ => q.1 * bump q.1) (x, 0)
  have hh : ∀ x : ℝ, DifferentiableAt ℝ h x ∧ deriv h x ≤ 1 := fun x => by
    obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int x
    rcases lt_or_eq_of_le ht.2 with htπ | rfl
    · have he : h =ᶠ[𝓝 (t + n * (2 * π))] fun y => (y - n * (2 * π)) * bump (y - n * (2 * π)) := by
        filter_upwards [Ioo_mem_nhds (show -π + n * (2 * π) < t + n * (2 * π) by linarith [ht.1])
          (show t + n * (2 * π) < π + n * (2 * π) by linarith)] with y hy
        show periodize _ (y, 0) = _
        conv_lhs => rw [← sub_add_cancel y (n * (2 * π))]
        rw [periodize_eq _ n ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      have hd : HasDerivAt (fun y => (y - n * (2 * π)) * bump (y - n * (2 * π)))
          (1 * bump t + t * deriv bump t) (t + n * (2 * π)) := by
        have hb : HasDerivAt bump (deriv bump t) (t + n * (2 * π) - n * (2 * π)) := by
          rw [add_sub_cancel_right]
          exact (contDiff_bump.differentiable (by simp) t).hasDerivAt
        have h1 : HasDerivAt (fun y : ℝ => y - n * (2 * π)) 1 (t + n * (2 * π)) :=
          (hasDerivAt_id _).sub_const _
        have h2 := h1.mul (hb.comp (t + n * (2 * π)) h1)
        exact h2.congr_deriv (by simp)
      refine ⟨(hd.congr_of_eventuallyEq he).differentiableAt, ?_⟩
      rw [(hd.congr_of_eventuallyEq he).deriv, one_mul]
      linarith [(bump_mem_Icc t).2, mul_deriv_bump_nonpos t]
    · have he : h =ᶠ[𝓝 (π + n * (2 * π))] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (π + n * (2 * π)) one_pos] with y hy
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        obtain ⟨t', n', ht', rfl⟩ := exists_eq_add_int y
        show periodize _ (t' + n' * (2 * π), 0) = _
        rw [periodize_eq _ n' ht']
        show t' * bump t' = 0
        rw [bump_eq_zero ?_, mul_zero]
        have := le_abs_of_dist_lt ht' (abs_lt.2 hy)
        linarith [pi_gt_three]
      exact ⟨((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq he).differentiableAt,
        by rw [he.deriv_eq, deriv_const]; exact zero_le_one⟩
  have hd : HasDerivAt (circleSqueeze η) (1 - (1 - η) * deriv h s) s :=
    (hasDerivAt_id s).sub ((hh s).1.hasDerivAt.const_mul (1 - η))
  rw [hd.deriv]
  nlinarith [(hh s).2]

end HandleCalculus.Cerf

end
