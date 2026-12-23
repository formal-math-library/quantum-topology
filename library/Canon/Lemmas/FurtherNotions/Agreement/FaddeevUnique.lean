/-
The extension of Faddeev's quantum dilogarithm to all parameters is unique.
-/
import Canon.Lemmas.FurtherNotions.Agreement.FaddeevPhi

/-!
# Uniqueness of the extension of the quantum dilogarithm

The quotient of infinite products determines Faddeev's quantum dilogarithm for all its parameters.
On the real line and below it there are no poles, for any parameter.  So a holomorphic function of
the parameter is known there from its values for `Im b² > 0`.

## Main results

* `FurtherNotions.eq_faddeevPhiC_of_extension`: the extension is the function given by the integral.
-/

open Complex Filter Topology Set
open AndersenKashaev (inv_re_pos)

open scoped Real

namespace FurtherNotions

variable {b x : ℂ}

/-- The heights of the poles. -/
theorem im_dilogPole_add (b : ℂ) (m n : ℕ) : (dilogPole b + m * (I * b) + n * (I * b⁻¹)).im =
    (m + 1 / 2) * b.re + (n + 1 / 2) * b⁻¹.re := by
  rw [dilogPole, show I / 2 * (b + b⁻¹) + m * (I * b) + n * (I * b⁻¹) =
    I * (((m + 1 / 2 : ℝ) : ℂ) * b + ((n + 1 / 2 : ℝ) : ℂ) * b⁻¹) by push_cast; ring, I_mul_im,
    add_re, re_ofReal_mul, re_ofReal_mul]

/-- The height of the first pole. -/
theorem dilogPole_im (b : ℂ) : (dilogPole b).im = (b.re + b⁻¹.re) / 2 := by
  have := im_dilogPole_add b 0 0
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at this
  rw [this]
  ring

theorem dilogPole_im_pos (hb : 0 < b.re) : 0 < (dilogPole b).im := by
  rw [dilogPole_im]
  linarith [inv_re_pos hb]

/-- There are no poles below the first one. -/
theorem ne_dilogPole (hb : 0 < b.re) (hx : x.im < (dilogPole b).im) (m n : ℕ) :
    x ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹) := by
  rintro rfl
  have := inv_re_pos hb
  rw [im_dilogPole_add, dilogPole_im] at hx
  have : 0 ≤ m * b.re + n * b⁻¹.re := by positivity
  linarith

/-- The points that are not poles form an open set. -/
theorem isOpen_ne_dilogPole (hb : 0 < b.re) :
    IsOpen {x : ℂ | ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  set r := min b.re b⁻¹.re
  have hr : 0 < r := lt_min hb (inv_re_pos hb)
  obtain ⟨N, hN⟩ := exists_nat_gt ((x.im + 1) / r)
  rw [div_lt_iff₀ hr] at hN
  have h1 : ∀ᶠ y : ℂ in 𝓝 x, ∀ m ∈ Finset.range N, ∀ n ∈ Finset.range N,
      y ≠ dilogPole b + m * (I * b) + n * (I * b⁻¹) :=
    (eventually_all_finset _).2 fun m _ => (eventually_all_finset _).2 fun n _ =>
      eventually_ne_nhds (hx m n)
  filter_upwards [h1, continuous_im.continuousAt.eventually_lt_const (lt_add_one x.im)]
    with y h1 h2 m n h
  have h3 : (m + n + 1) * r < N * r := by
    have h4 := h ▸ im_dilogPole_add b m n
    nlinarith [min_le_left b.re b⁻¹.re, min_le_right b.re b⁻¹.re]
  have hmn : m + n + 1 < N := by exact_mod_cast lt_of_mul_lt_mul_right h3 hr.le
  exact h1 m (Finset.mem_range.2 (by omega)) n (Finset.mem_range.2 (by omega)) h

/-- **The extension to all parameters is unique.**  At an argument on the real line or below it, a
holomorphic function of `b` that is the quantum dilogarithm for `Im b² > 0` is the function given by
the integral. -/
theorem eq_faddeevPhiC_of_extension (hx : x.im ≤ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {b | 0 < b.re})
    (h : ∀ b : dilogParameters, 0 < b.1.re → f b = quantumDilogarithm b x)
    (hb : 0 < b.re) : f b = faddeevPhiC b x := by
  have ho : IsOpen {b : ℂ | 0 < b.re} := isOpen_lt continuous_const continuous_re
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (fun c hc => (DifferentiableAt.comp c
      (f := fun c : ℂ => (c, x)) (differentiableAt_faddeevPhiC hc
        (ne_dilogPole hc (hx.trans_lt (dilogPole_im_pos hc))))
        (by fun_prop)).differentiableWithinAt) ho)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1 + I) (by simp) ?_ hb
  filter_upwards [continuous_re.continuousAt.eventually_const_lt (by simp : 0 < (1 + I).re),
    continuous_im.continuousAt.eventually_const_lt (by simp : 0 < (1 + I).im)] with c hc hc'
  have hsq : 0 < (c ^ 2).im := by
    rw [sq, mul_im]
    positivity
  exact (h ⟨c, hsq⟩ hc).trans (congrFun (quantumDilogarithm_eq_faddeevPhiC (b := ⟨c, hsq⟩) hc) x)

end FurtherNotions
