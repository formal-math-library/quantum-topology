/-
Regular curves on a round rim.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.HoledPlane
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves on a round rim

A regular curve on a circle of the plane goes round it in one direction, the velocity at a right
angle to the radius.  So its velocity turns as much as it does round the centre, and a closed curve
that goes round the centre passes through every point of the circle and moves in the direction of
its turns.

## Main results

* `FloerTheory.AbsoluteGrading.im_increment_deriv_round`: the turning.
* `FloerTheory.AbsoluteGrading.mul_im_pos_of_loopTurns`: the direction.
* `FloerTheory.AbsoluteGrading.exists_eq_of_loopTurns_ne_zero`: every point is passed.
-/

noncomputable section

open Set Complex FloerAnalysis.Increment
open scoped Topology Real Interval

namespace FloerTheory.AbsoluteGrading

variable {F : ℝ → ℂ} {P : ℂ} {r : ℝ}

/-- The velocity is at a right angle to the radius. -/
theorem re_deriv_div_eq_zero (hF : ContDiff ℝ 1 F) (hr : ∀ θ, ‖F θ - P‖ = r) (θ : ℝ) :
    (deriv F θ / (F θ - P)).re = 0 := by
  have h := ((hF.differentiable one_ne_zero θ).hasDerivAt.sub_const P).norm_sq
  have h' : HasDerivAt (fun x => ‖F x - P‖ ^ 2) 0 θ := by
    simp only [hr]
    exact hasDerivAt_const θ (r ^ 2)
  have e := h.unique h'
  rw [Complex.inner] at e
  rcases eq_or_ne (F θ - P) 0 with h0 | h0
  · simp [h0]
  rw [Complex.div_re]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at e
  rw [← add_div, div_eq_zero_iff]
  left
  linarith

/-- The angular speed has one sign. -/
theorem im_deriv_div_pos_or_neg (hF : ContDiff ℝ 1 F) (hr : ∀ θ, ‖F θ - P‖ = r) (hr0 : 0 < r)
    (hreg : ∀ θ, deriv F θ ≠ 0) :
    (∀ θ, 0 < (deriv F θ / (F θ - P)).im) ∨ ∀ θ, (deriv F θ / (F θ - P)).im < 0 := by
  have h0 : ∀ θ, F θ - P ≠ 0 := fun θ e => by
    have := hr θ
    rw [e, norm_zero] at this
    linarith
  have hc : Continuous fun θ => (deriv F θ / (F θ - P)).im :=
    Complex.continuous_im.comp ((hF.continuous_deriv le_rfl).div
      (hF.continuous.sub continuous_const) h0)
  have hne : ∀ θ, (deriv F θ / (F θ - P)).im ≠ 0 := fun θ e =>
    div_ne_zero (hreg θ) (h0 θ) (Complex.ext (re_deriv_div_eq_zero hF hr θ) e)
  by_cases hp : ∀ θ, 0 < (deriv F θ / (F θ - P)).im
  · exact Or.inl hp
  push Not at hp
  obtain ⟨u, hu⟩ := hp
  refine Or.inr fun θ => lt_of_not_ge fun hθ => ?_
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := u) (b := θ) hc.continuousOn
    (mem_uIcc.2 (Or.inl ⟨hu, hθ⟩) : (0 : ℝ) ∈ _)
  exact hne x hx

/-- **The velocity turns as the curve does round the centre.** -/
theorem im_increment_deriv_round (hF : ContDiff ℝ 1 F) (hr : ∀ θ, ‖F θ - P‖ = r) (hr0 : 0 < r)
    (hreg : ∀ θ, deriv F θ ≠ 0) (a b : ℝ) :
    (increment (deriv F) a b).im = (increment (fun θ => F θ - P) a b).im := by
  have h0 : ∀ θ, F θ - P ≠ 0 := fun θ e => by
    have := hr θ
    rw [e, norm_zero] at this
    linarith
  set q : ℝ → ℂ := fun θ => deriv F θ / (F θ - P) with hq
  have hqc : Continuous q := (hF.continuous_deriv le_rfl).div (hF.continuous.sub continuous_const) h0
  have hre : ∀ θ, (q θ).re = 0 := re_deriv_div_eq_zero hF hr
  have hsign := im_deriv_div_pos_or_neg hF hr hr0 hreg
  have hslit : ∀ θ, q θ ∈ slitPlane := fun θ => Or.inr (by
    rcases hsign with h | h
    exacts [(h θ).ne', (h θ).ne])
  have hq0 : ∀ θ, q θ ≠ 0 := fun θ => div_ne_zero (hreg θ) (h0 θ)
  have harg : arg (q b) = arg (q a) := by
    rcases hsign with h | h
    · rw [arg_eq_pi_div_two_iff.2 ⟨hre b, h b⟩, arg_eq_pi_div_two_iff.2 ⟨hre a, h a⟩]
    · rw [arg_eq_neg_pi_div_two_iff.2 ⟨hre b, h b⟩, arg_eq_neg_pi_div_two_iff.2 ⟨hre a, h a⟩]
  rw [← increment_congr (f := fun θ => q θ * (F θ - P)) (g := deriv F)
      (fun θ _ => div_mul_cancel₀ _ (h0 θ)),
    increment_mul hqc.continuousOn (fun θ _ => hq0 θ)
      (show ContinuousOn (fun θ => F θ - P) _ from (hF.continuous.sub continuous_const).continuousOn)
      fun θ _ => h0 θ,
    increment_eq (hqc.continuousOn.clog fun θ _ => hslit θ) fun θ _ => exp_log (hq0 θ)]
  simp [log_im, harg]

/-- **A closed curve moves in the direction of its turns.** -/
theorem mul_im_pos_of_loopTurns {G : Circle → ℂ} {k : ℤ}
    (hF : ContDiff ℝ 1 fun θ => G (Circle.exp θ)) (hr : ∀ t, ‖G t - P‖ = r) (hr0 : 0 < r)
    (hreg : ∀ θ, deriv (fun θ => G (Circle.exp θ)) θ ≠ 0)
    (hk : loopTurns (fun t => G t - P) = k) (θ : ℝ) :
    0 < (k : ℝ) * (deriv (fun θ => G (Circle.exp θ)) θ / (G (Circle.exp θ) - P)).im := by
  set F := fun θ => G (Circle.exp θ) with hFdef
  set ρ : ℝ → ℝ := fun θ => (deriv F θ / (F θ - P)).im with hρdef
  have h0 : ∀ θ, F θ - P ≠ 0 := fun θ e => by
    have := hr (Circle.exp θ)
    rw [show G (Circle.exp θ) - P = 0 from e, norm_zero] at this
    linarith
  have hρ : Continuous ρ := Complex.continuous_im.comp ((hF.continuous_deriv le_rfl).div
    (hF.continuous.sub continuous_const) h0)
  have hq : ∀ θ, deriv F θ = (ρ θ : ℂ) * I * (F θ - P) := fun θ => by
    rw [show (ρ θ : ℂ) * I = deriv F θ / (F θ - P) from Complex.ext
      (by simp [re_deriv_div_eq_zero hF (fun θ => hr _) θ]) (by simp [hρdef]),
      div_mul_cancel₀ _ (h0 θ)]
  set A : ℝ → ℝ := fun θ => ∫ t in (0 : ℝ)..θ, ρ t with hAdef
  have hA : ∀ θ, HasDerivAt A (ρ θ) θ := fun θ =>
    intervalIntegral.integral_hasDerivAt_right (hρ.intervalIntegrable _ _)
      (hρ.stronglyMeasurableAtFilter _ _) hρ.continuousAt
  have hconst : ∀ θ, (F θ - P) * exp (-(A θ * I)) = F 0 - P := fun θ => by
    have hd : ∀ x, HasDerivAt (fun x => (F x - P) * exp (-(A x * I))) 0 x := fun x => by
      refine (((hF.differentiable one_ne_zero x).hasDerivAt.sub_const P).mul
        (((hA x).ofReal_comp.mul_const I).neg.cexp)).congr_deriv ?_
      rw [hq x]
      ring
    have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) θ 0
    simpa [hAdef] using this
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun θ => (hA θ).continuousAt
  have hGc : Continuous fun t => G t - P :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2
      (hF.continuous.sub continuous_const)
  have hG0 : ∀ t, G t - P ≠ 0 := fun t => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective t
    exact h0 x
  have e := loopTurns_mul_two_pi hGc hG0 0
  rw [hk, zero_add, increment_eq (L := fun x => log (F 0 - P) + A x * I)
    (continuous_const.add ((continuous_ofReal.comp hAc).mul continuous_const)).continuousOn
    (fun x _ => by
      rw [exp_add, exp_log (h0 0), ← hconst x, mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
        mul_one])] at e
  have ek : A (2 * π) = k * (2 * π) := by
    have := congrArg Complex.im e
    have hA0 : A 0 = 0 := by simp [hAdef]
    simp [hA0] at this
    linarith
  rcases im_deriv_div_pos_or_neg hF (fun θ => hr _) hr0 hreg with h | h
  · have hpos : 0 < A (2 * π) := intervalIntegral.intervalIntegral_pos_of_pos
      (hρ.intervalIntegrable _ _) (fun x => h x) Real.two_pi_pos
    exact mul_pos (pos_of_mul_pos_left (ek ▸ hpos) Real.two_pi_pos.le) (h θ)
  · have hneg : 0 < -A (2 * π) := by
      rw [hAdef, ← intervalIntegral.integral_neg]
      exact intervalIntegral.intervalIntegral_pos_of_pos (hρ.neg.intervalIntegrable _ _)
        (fun x => neg_pos.2 (h x)) Real.two_pi_pos
    have hk0 : (k : ℝ) < 0 := by nlinarith [Real.two_pi_pos]
    exact mul_pos_of_neg_of_neg hk0 (h θ)

/-- **A loop on a circle with turns passes every point of it.** -/
theorem exists_eq_of_loopTurns_ne_zero {G : Circle → ℂ} (hG : Continuous G)
    (hr : ∀ t, ‖G t - P‖ = r) (hr0 : 0 < r) (hk : loopTurns (fun t => G t - P) ≠ 0) {w : ℂ}
    (hw : ‖w - P‖ = r) : ∃ t, G t = w := by
  by_contra hne
  push Not at hne
  have hd : w - P ≠ 0 := fun e => by rw [e, norm_zero] at hw; linarith
  have hs : ∀ t, -((G t - P) / (w - P)) ∈ slitPlane := fun t => by
    rw [mem_slitPlane_iff_not_le_zero]
    intro hle
    obtain ⟨hre, him⟩ := Complex.le_def.1 hle
    have h1 : ‖(G t - P) / (w - P)‖ = 1 := by rw [norm_div, hr, hw, div_self hr0.ne']
    set u := (G t - P) / (w - P) with hu
    simp only [neg_re, neg_im, zero_re, zero_im] at hre him
    have him' : u.im = 0 := by linarith
    have h2 : u = 1 := Complex.ext (by
      rw [Complex.norm_def, normSq_apply, him', mul_zero, add_zero,
        Real.sqrt_mul_self_eq_abs, abs_of_nonneg (by linarith)] at h1
      simpa using h1) (by simpa using him')
    exact hne t (sub_left_injective ((div_eq_one_iff_eq hd).1 h2))
  set L : Circle → ℂ := fun t => log (-((G t - P) / (w - P))) + log (-(w - P))
  have hL : Continuous L := (Continuous.clog ((hG.sub continuous_const).div_const _).neg hs).add
    continuous_const
  refine hk (Eq.trans (congrArg loopTurns (funext fun t => ?_)) (loopTurns_exp hL))
  rw [exp_add, exp_log (slitPlane_ne_zero (hs t)), exp_log (neg_ne_zero.2 hd), neg_mul_neg,
    div_mul_cancel₀ _ hd]

end FloerTheory.AbsoluteGrading
