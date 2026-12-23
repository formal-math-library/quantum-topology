/-
Profiles of a jog.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Profiles of a jog

A jog in a vertical interval, read on the parameter `u ∈ [0, 3]`: the sideways step is taken on
`[1, 2]`, where the progress along the line halts; the height is a sine wave, negative exactly
there, which becomes constant at both ends.  Changes made inside an interval shorter than a period
are repeated periodically by `periodicPatch`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel.Framing

/-- The smooth step from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
def step (a b u : ℝ) : ℝ := Real.smoothTransition ((u - a) / (b - a))

/-- The smooth function that is `1` on `[b, c]` and vanishes outside `[a, e]`. -/
def plateau (a b c e u : ℝ) : ℝ := step a b u * (1 - step c e u)

variable {a b c e u : ℝ}

theorem step_eq_zero (hab : a < b) (h : u ≤ a) : step a b u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem step_eq_one (hab : a < b) (h : b ≤ u) : step a b u = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem step_mem (a b u : ℝ) : step a b u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_pos (hab : a < b) (h : a < u) : 0 < step a b u :=
  Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))

theorem step_lt_one (hab : a < b) (h : u < b) : step a b u < 1 :=
  Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (by linarith)).2 (by linarith))

theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem plateau_mem (a b c e u : ℝ) : plateau a b c e u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (step_mem a b u).1 (sub_nonneg.2 (step_mem c e u).2),
    mul_le_one₀ (step_mem a b u).2 (sub_nonneg.2 (step_mem c e u).2)
      (sub_le_self _ (step_mem c e u).1)⟩

theorem plateau_eq_one (hab : a < b) (hce : c < e) (h1 : b ≤ u) (h2 : u ≤ c) :
    plateau a b c e u = 1 := by
  rw [plateau, step_eq_one hab h1, step_eq_zero hce h2, sub_zero, one_mul]

theorem plateau_eq_zero (hab : a < b) (hce : c < e) (h : u ≤ a ∨ e ≤ u) :
    plateau a b c e u = 0 := by
  rcases h with h | h
  · rw [plateau, step_eq_zero hab h, zero_mul]
  · rw [plateau, step_eq_one hce h, sub_self, mul_zero]

theorem contDiff_plateau (a b c e : ℝ) : ContDiff ℝ ∞ (plateau a b c e) :=
  (contDiff_step a b).mul (contDiff_const.sub (contDiff_step c e))

theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

theorem deriv_step_pos (h : u ∈ Ioo a b) : 0 < deriv (step a b) u := by
  set x := (u - a) / (b - a) with hx
  have hab : a < b := h.1.trans h.2
  have hx0 : 0 < x := div_pos (sub_pos.2 h.1) (sub_pos.2 hab)
  have hx1 : 0 < 1 - x := sub_pos.2 ((div_lt_one (sub_pos.2 hab)).2 (by linarith [h.2]))
  have h2 : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (-((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) x := by
    simpa [Function.comp_def] using
      (hasDerivAt_expNegInvGlue (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hs := (hasDerivAt_expNegInvGlue x).div ((hasDerivAt_expNegInvGlue x).add h2)
    (Real.smoothTransition.pos_denom x).ne'
  have h3 : HasDerivAt (step a b) _ u :=
    HasDerivAt.comp (h₂ := Real.smoothTransition) u hs
      (((hasDerivAt_id u).sub_const a).div_const (b - a))
  rw [h3.deriv]
  refine mul_pos (div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom x) 2))
    (div_pos one_pos (sub_pos.2 hab))
  have p1 := expNegInvGlue.pos_of_pos hx0
  have p2 := expNegInvGlue.pos_of_pos hx1
  simp only [Pi.add_apply]
  have q1 : 0 < x⁻¹ ^ 2 := pow_pos (inv_pos.2 hx0) 2
  have q2 : 0 < (1 - x)⁻¹ ^ 2 := pow_pos (inv_pos.2 hx1) 2
  nlinarith [mul_pos (mul_pos q1 p1) p2, mul_pos (mul_pos q2 p2) p1]

theorem deriv_eq_zero_of_eqOn {f : ℝ → ℝ} (hf : Differentiable ℝ f) {k : ℝ} (hab : a < b)
    (h : EqOn f (fun _ => k) (Icc a b)) (hu : u ∈ Icc a b) : deriv f u = 0 := by
  rw [← (hf u).derivWithin (uniqueDiffOn_Icc hab u hu), derivWithin_congr h (h hu),
    derivWithin_fun_const, Pi.zero_apply]

theorem deriv_step_eq_zero (hab : a < b) (h : u ∉ Ioo a b) : deriv (step a b) u = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact deriv_eq_zero_of_eqOn ((contDiff_step a b).differentiable (by simp))
      (show u - 1 < a by linarith) (fun x hx => step_eq_zero hab hx.2) ⟨by linarith, h⟩
  · exact deriv_eq_zero_of_eqOn ((contDiff_step a b).differentiable (by simp))
      (show b < u + 1 by linarith) (fun x hx => step_eq_one hab hx.1) ⟨h, by linarith⟩

theorem deriv_step_nonneg (hab : a < b) (u : ℝ) : 0 ≤ deriv (step a b) u :=
  (Real.smoothTransition.monotone.comp
    fun x y hxy => div_le_div_of_nonneg_right (by linarith) (by linarith)).deriv_nonneg

/-! ### The profiles -/

/-- The progress along the line. -/
def progress (u : ℝ) : ℝ := u + (3 / 2 - u) * plateau (1 / 2) 1 2 (5 / 2) u

/-- The height. -/
def height (u : ℝ) : ℝ :=
  1 - plateau (1 / 4) (1 / 2) (5 / 2) (11 / 4) u * (1 - Real.sin (π * u))

theorem contDiff_progress : ContDiff ℝ ∞ progress :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul (contDiff_plateau _ _ _ _))

theorem contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_const.sub ((contDiff_plateau _ _ _ _).mul
    (contDiff_const.sub (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))

theorem progress_eq_self (h : u ≤ 1 / 2 ∨ 5 / 2 ≤ u) : progress u = u := by
  rw [progress, plateau_eq_zero (by norm_num) (by norm_num) h, mul_zero, add_zero]

theorem progress_eq_halt (h1 : 1 ≤ u) (h2 : u ≤ 2) : progress u = 3 / 2 := by
  rw [progress, plateau_eq_one (by norm_num) (by norm_num) h1 h2]
  ring

theorem deriv_progress_pos (h : u ∉ Icc (1 : ℝ) 2) : 0 < deriv progress u := by
  have hd : ∀ a b, HasDerivAt (step a b) (deriv (step a b) u) u := fun a b =>
    ((contDiff_step a b).differentiable (by simp) u).hasDerivAt
  have hp : HasDerivAt progress _ u :=
    (hasDerivAt_id u).add (((hasDerivAt_id u).const_sub (3 / 2)).mul
      ((hd (1 / 2) 1).mul ((hd 2 (5 / 2)).const_sub 1)))
  rw [hp.deriv]
  simp only [id_eq, plateau]
  have n1 := deriv_step_nonneg (show (1 / 2 : ℝ) < 1 by norm_num) u
  have n2 := deriv_step_nonneg (show (2 : ℝ) < 5 / 2 by norm_num) u
  rcases lt_or_ge u 1 with h1 | h1
  · rw [deriv_step_eq_zero (by norm_num) (fun hm => by linarith [hm.1] : u ∉ Ioo (2 : ℝ) (5 / 2)),
      step_eq_zero (by norm_num) (by linarith : u ≤ 2)]
    nlinarith [step_lt_one (show (1 / 2 : ℝ) < 1 by norm_num) h1]
  · have h2 : 2 < u := not_le.1 fun h2 => h ⟨h1, h2⟩
    rw [deriv_step_eq_zero (by norm_num) (fun hm => by linarith [hm.2] : u ∉ Ioo (1 / 2 : ℝ) 1),
      step_eq_one (by norm_num) h1]
    nlinarith [step_pos (show (2 : ℝ) < 5 / 2 by norm_num) h2]

theorem deriv_progress_nonneg (u : ℝ) : 0 ≤ deriv progress u := by
  by_cases h : u ∈ Icc (1 : ℝ) 2
  · rw [deriv_eq_zero_of_eqOn (contDiff_progress.differentiable (by simp)) one_lt_two
      (fun x hx => progress_eq_halt hx.1 hx.2) h]
  exact (deriv_progress_pos h).le

theorem monotone_progress : Monotone progress :=
  monotone_of_deriv_nonneg (contDiff_progress.differentiable (by simp)) deriv_progress_nonneg

theorem progress_mem (h : u ∈ Ioo (0 : ℝ) 3) : progress u ∈ Ioo (0 : ℝ) 3 := by
  refine ⟨?_, ?_⟩
  · have h1 := monotone_progress (min_le_left u (1 / 2))
    rw [progress_eq_self (Or.inl (min_le_right _ _))] at h1
    exact lt_of_lt_of_le (lt_min h.1 (by norm_num)) h1
  · have h1 := monotone_progress (le_max_left u (5 / 2))
    rw [progress_eq_self (Or.inr (le_max_right _ _))] at h1
    exact lt_of_le_of_lt h1 (max_lt h.2 (by norm_num))

theorem height_eq_one (h : u ≤ 1 / 4 ∨ 11 / 4 ≤ u) : height u = 1 := by
  rw [height, plateau_eq_zero (by norm_num) (by norm_num) h, zero_mul, sub_zero]

theorem height_eq_sin (h1 : 1 / 2 ≤ u) (h2 : u ≤ 5 / 2) : height u = Real.sin (π * u) := by
  rw [height, plateau_eq_one (by norm_num) (by norm_num) h1 h2]
  ring

theorem height_pos (h : u < 1 ∨ 2 < u) : 0 < height u := by
  by_cases h0 : u ≤ 1 / 4 ∨ 11 / 4 ≤ u
  · rw [height_eq_one h0]
    exact one_pos
  obtain ⟨h0, h5⟩ := not_or.1 h0
  rw [not_le] at h0 h5
  have hs : 0 < Real.sin (π * u) := by
    rcases h with h | h
    · exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    · rw [← Real.sin_sub_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
  obtain ⟨m0, m1⟩ := plateau_mem (1 / 4) (1 / 2) (5 / 2) (11 / 4) u
  rw [height]
  nlinarith [Real.sin_le_one (π * u), mul_nonneg (sub_nonneg.2 m1) hs.le]

theorem height_neg (h : u ∈ Ioo (1 : ℝ) 2) : height u < 0 := by
  rw [height_eq_sin (by linarith [h.1]) (by linarith [h.2]), ← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, h.2])
    (by nlinarith [Real.pi_pos, h.1])

theorem height_one : height 1 = 0 := by
  rw [height_eq_sin (by norm_num) (by norm_num), mul_one, Real.sin_pi]

theorem height_two : height 2 = 0 := by
  rw [height_eq_sin (by norm_num) (by norm_num), mul_comm, Real.sin_two_pi]

theorem deriv_height (h : u ∈ Ioo (1 / 2 : ℝ) (5 / 2)) :
    deriv height u = π * Real.cos (π * u) := by
  have he : height =ᶠ[𝓝 u] fun x => Real.sin (π * x) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx using height_eq_sin hx.1.le hx.2.le
  have hd : HasDerivAt (fun x => Real.sin (π * x)) (Real.cos (π * u) * (π * 1)) u :=
    ((hasDerivAt_id u).const_mul π).sin
  rw [he.deriv_eq, hd.deriv]
  ring

/-! ### Periodic patches -/

/-- The function with period `2π` that equals `G` on `[s, s + 2π)`. -/
def periodicPatch {E : Type*} (s : ℝ) (G : ℝ → E) (θ : ℝ) : E :=
  G (toIcoMod Real.two_pi_pos s θ)

variable {E : Type*} {s : ℝ} {G : ℝ → E}

theorem periodic_periodicPatch (s : ℝ) (G : ℝ → E) : Periodic (periodicPatch s G) (2 * π) :=
  fun θ => congrArg G (toIcoMod_add_right Real.two_pi_pos s θ)

theorem periodicPatch_eq {θ : ℝ} (h : θ ∈ Ico s (s + 2 * π)) :
    periodicPatch s G θ = G θ := by
  rw [periodicPatch, (toIcoMod_eq_self Real.two_pi_pos).2 h]

theorem periodicPatch_eq_zero [Zero E] {s' e θ : ℝ} (hG : ∀ x, x ∉ Ioo s' e → G x = 0)
    (h : ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo s' e) : periodicPatch s G θ = 0 := by
  refine hG _ fun hm => h (-toIcoDiv Real.two_pi_pos s θ) ?_
  rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos s θ, zsmul_eq_mul] at hm
  push_cast
  rwa [neg_mul, ← sub_eq_add_neg]

theorem contDiff_periodicPatch [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Type*}
    [NormedAddCommGroup T] [NormedSpace ℝ T] {G : T → ℝ → E} {s' e' : ℝ}
    (hs : s < s') (he : e' < s + 2 * π) (hG : ContDiff ℝ ∞ (uncurry G))
    (h0 : ∀ t x, x ∉ Ioo s' e' → G t x = 0) :
    ContDiff ℝ ∞ fun p : T × ℝ => periodicPatch s (G p.1) p.2 := by
  set F := fun p : T × ℝ => periodicPatch s (G p.1) p.2
  refine contDiff_iff_contDiffAt.2 fun ⟨t, θ⟩ => ?_
  set n := toIcoDiv Real.two_pi_pos s θ
  set x := toIcoMod Real.two_pi_pos s θ with hxdef
  have hm : x ∈ Ico s (s + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hx : θ = x + n * (2 * π) := by
    rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos s θ, zsmul_eq_mul]
  have hshift : F = fun p => F (p.1, p.2 - n * (2 * π)) :=
    funext fun p => ((periodic_periodicPatch s (G p.1)).sub_int_mul_eq n).symm
  rw [hshift]
  refine ContDiffAt.comp (g := F) (t, θ) ?_
    (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
  rw [show (t, θ - n * (2 * π)) = (t, x) by rw [hx, add_sub_cancel_right]]
  rcases eq_or_lt_of_le hm.1 with h | h
  · have e : F =ᶠ[𝓝 (t, x)] fun _ => (0 : E) := by
      filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds
        (show max (e' - 2 * π) (s - 2 * π) < x from
          max_lt (by linarith) (by linarith [Real.two_pi_pos]))
        (show x < min s' (s + 2 * π) from lt_min (by linarith) hm.2))] with p hp
      obtain ⟨hy1, hy2⟩ := hp
      rw [max_lt_iff] at hy1
      rw [lt_min_iff] at hy2
      show periodicPatch s (G p.1) p.2 = 0
      rcases le_or_gt s p.2 with h1 | h1
      · rw [periodicPatch_eq ⟨h1, hy2.2⟩]
        refine h0 _ _ fun h2 => ?_
        linarith [h2.1, hy2.1]
      · rw [← periodic_periodicPatch s (G p.1) p.2,
          periodicPatch_eq ⟨by linarith [hy1.2], by linarith⟩]
        refine h0 _ _ fun h2 => ?_
        linarith [h2.2, hy1.1]
    exact contDiffAt_const.congr_of_eventuallyEq e
  · refine hG.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds h hm.2)] with p hp
    exact periodicPatch_eq ⟨hp.1.le, hp.2⟩

/-- A patch of a smooth function is smooth. -/
theorem contDiff_periodicPatch_of [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ → E}
    {s' e' : ℝ} (hs : s < s') (he : e' < s + 2 * π) (hG : ContDiff ℝ ∞ G)
    (h0 : ∀ x, x ∉ Ioo s' e' → G x = 0) : ContDiff ℝ ∞ (periodicPatch s G) := by
  have hu : ContDiff ℝ ∞ (uncurry fun _ : ℝ => G) := hG.comp contDiff_snd
  exact ContDiff.comp (g := fun p : ℝ × ℝ => periodicPatch s G p.2) (f := fun x : ℝ => ((0 : ℝ), x))
    (contDiff_periodicPatch hs he hu fun _ => h0) (contDiff_const.prodMk contDiff_id)

end Knot.SpineModel.Framing

end
