/-
Lemmas only: the arguments of directions under real-linear maps that preserve orientation.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.OrientedTriangle
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.WirtingerMap

/-!
# Directions under diffeomorphisms

A real-linear map `L v = a (v + μ v̄)` of the plane with `|μ| < 1` moves the argument of a direction
by a continuous function of `a`, `μ` and the argument, and keeps the order of two directions within
a half turn.

## Main definitions

* `FurtherTheory.FloerNaturality.carriedArg`: the argument of the image.

## Main results

* `FurtherTheory.FloerNaturality.turn_map_eq`: it is the argument of the image.
* `FurtherTheory.FloerNaturality.carriedArg_sub_mem`: the order is kept.
-/

open Set Complex HeegaardFloer.ClassMaslov FloerAnalysis FloerAnalysis.Beltrami
open scoped Real ComplexConjugate

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- The argument of the image of a vector with the argument `θ` under the real-linear map with the
complex linear part `exp u` and the coefficient `μ`. -/
def carriedArg (u μ : ℂ) (θ : ℝ) : ℝ :=
  u.im + θ + (1 + μ * exp ((-(2 * θ) : ℝ) * I)).arg

variable {u μ : ℂ} {θ θ' : ℝ}

theorem re_one_add_mul_exp_pos (hμ : ‖μ‖ < 1) (t : ℝ) : 0 < (1 + μ * exp (t * I)).re := by
  have h := neg_abs_le (μ * exp (t * I)).re
  have h' := abs_re_le_norm (μ * exp (t * I))
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one] at h'
  rw [add_re, one_re]
  linarith

/-- The image of a vector has the carried argument. -/
theorem turn_map_eq {L : ℂ →L[ℝ] ℂ} (hu : dzMap L = exp u) (hL : dbarMap L = μ * dzMap L)
    (hμ : ‖μ‖ < 1) {v : ℂ} (hv : turn v = exp ((2 * θ : ℝ) * I)) :
    turn (L v) = exp ((2 * carriedArg u μ θ : ℝ) * I) := by
  have hv0 : v ≠ 0 := fun h => exp_ne_zero _ (hv.symm.trans (by simp [h, turn]))
  have hn : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv0)
  have hconj : conj v = v * exp ((-(2 * θ) : ℝ) * I) := by
    have h1 : v ^ 2 = ‖v‖ ^ 2 * exp ((2 * θ : ℝ) * I) := by
      rw [← hv, turn, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hn)]
    have h2 : v * conj v = ‖v‖ ^ 2 := mul_conj' v
    have h3 : exp ((2 * θ : ℝ) * I) * exp ((-(2 * θ) : ℝ) * I) = 1 := by
      rw [← exp_add, ← add_mul, ← ofReal_add, add_neg_cancel, ofReal_zero, zero_mul, exp_zero]
    refine mul_left_cancel₀ hv0 ?_
    rw [h2, ← mul_assoc, ← pow_two, h1, mul_assoc, h3, mul_one]
  have hc : 1 + μ * exp ((-(2 * θ) : ℝ) * I) ≠ 0 := fun h =>
    (re_one_add_mul_exp_pos hμ _).ne' (by rw [h, zero_re])
  have e : L v = exp u * (v * (1 + μ * exp ((-(2 * θ) : ℝ) * I))) := by
    rw [map_eq_dz_add_dbar, hL, hu, hconj]
    ring
  rw [e, turn_mul, turn_mul, hv, Polygon.turn_exp, Polygon.turn_eq_exp_arg hc, ← exp_add,
    ← exp_add]
  congr 1
  simp only [carriedArg]
  push_cast
  ring

/-- The opposite direction is carried to the opposite direction. -/
theorem carriedArg_sub_pi : carriedArg u μ (θ - π) = carriedArg u μ θ - π := by
  have h : exp ((-(2 * (θ - π)) : ℝ) * I) = exp ((-(2 * θ) : ℝ) * I) := by
    rw [show ((-(2 * (θ - π)) : ℝ) * I : ℂ) = (-(2 * θ) : ℝ) * I + 2 * π * I by push_cast; ring]
    exact exp_periodic _
  rw [carriedArg, carriedArg, h]
  ring

/-- Directions less than a half turn apart stay so, in the same order. -/
theorem carriedArg_sub_mem (hμ : ‖μ‖ < 1) (h : θ' - θ ∈ Ioo 0 π) :
    carriedArg u μ θ' - carriedArg u μ θ ∈ Ioo 0 π := by
  have hval : ∀ t : ℝ, exp (t * I) * (1 + μ * exp ((-(2 * t) : ℝ) * I)) =
      exp (t * I) + μ * conj (exp (t * I)) := fun t => by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_add, mul_one, mul_left_comm, ← exp_add]
    congr 3
    push_cast
    ring
  set c : ℝ → ℂ := fun t => 1 + μ * exp ((-(2 * t) : ℝ) * I)
  have hre : ∀ t, 0 < (c t).re := fun t => re_one_add_mul_exp_pos hμ _
  have hne : ∀ t, c t ≠ 0 := fun t h0 => (hre t).ne' (by rw [h0, zero_re])
  have harg : ∀ t, |(c t).arg| < π / 2 := fun t =>
    (abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre t)))
  have hpolar : ∀ t : ℝ, exp (t * I) * c t = ‖c t‖ * exp ((t + (c t).arg : ℝ) * I) := fun t => by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (c t)]
    rw [mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  set δ := carriedArg u μ θ' - carriedArg u μ θ with hδ
  have hδ' : δ = (θ' + (c θ').arg) - (θ + (c θ).arg) := by
    simp only [hδ, carriedArg, c]
    ring
  have hsin : 0 < Real.sin δ := by
    have h1 : (conj (exp (θ * I) * c θ) * (exp (θ' * I) * c θ')).im =
        ‖c θ‖ * ‖c θ'‖ * Real.sin δ := by
      rw [hpolar, hpolar, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I,
        mul_mul_mul_comm, ← exp_add, ← ofReal_mul, im_ofReal_mul, hδ',
        ← exp_ofReal_mul_I_im]
      congr 3
      push_cast
      ring
    have h2 : ∀ a b : ℂ, (conj (a + μ * conj a) * (b + μ * conj b)).im =
        (1 - normSq μ) * (conj a * b).im := fun a b => by
      simp only [map_add, map_mul, conj_conj, add_im, mul_im, mul_re, add_re, conj_re, conj_im,
        normSq_apply]
      ring
    have h3 : (conj (exp (θ * I)) * exp (θ' * I)).im = Real.sin (θ' - θ) := by
      rw [← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add, ← exp_ofReal_mul_I_im]
      congr 2
      push_cast
      ring
    rw [hval, hval, h2, h3] at h1
    have h4 : 0 < 1 - normSq μ := by
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg μ]
    have h5 := mul_pos h4 (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)
    rw [h1] at h5
    exact pos_of_mul_pos_right h5 (by positivity)
  have hb := abs_lt.1 (harg θ)
  have hb' := abs_lt.1 (harg θ')
  have hlo : -π < δ := by rw [hδ']; linarith [h.1, hb.2, hb'.1]
  have hhi : δ < 2 * π := by rw [hδ']; linarith [h.2, hb.1, hb'.2]
  refine ⟨lt_of_not_ge fun h0 => ?_, lt_of_not_ge fun h0 => ?_⟩
  · exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hlo.le)
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := δ - π) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at this
    linarith

/-- The carried argument is continuous. -/
theorem continuousOn_carriedArg {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → ℂ}
    {t : X → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (ht : ContinuousOn t s)
    (hlt : ∀ x ∈ s, ‖g x‖ < 1) : ContinuousOn (fun x => carriedArg (f x) (g x) (t x)) s := by
  have h1 : ContinuousOn (fun x => 1 + g x * exp ((-(2 * t x) : ℝ) * I)) s :=
    continuousOn_const.add (hg.mul (continuous_exp.comp_continuousOn
      ((continuous_ofReal.comp_continuousOn (continuousOn_const.mul ht).neg).mul
        continuousOn_const)))
  refine ((continuous_im.comp_continuousOn hf).add ht).add fun x hx => ?_
  exact ContinuousAt.comp_continuousWithinAt (f := fun x => 1 + g x * exp ((-(2 * t x) : ℝ) * I))
    (continuousAt_arg (Or.inl (re_one_add_mul_exp_pos (hlt x hx) _))) (h1 x hx)

end FurtherTheory.FloerNaturality

end
