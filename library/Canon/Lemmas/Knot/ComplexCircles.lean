/-
Round circles in the complex plane, as knots and links.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Circles in the complex plane

The unit circles `t ↦ a + exp (i t)` about real points `a` of the complex plane, as curves and as
links in the real normed space `ℂ`:

* `Knot.complexCircleCurve a`: the circle about `a`, run counterclockwise;
* `Knot.complexCircle`: the unit circle about `0`, a knot in the plane;
* `Knot.complexCircles`: the unit circles about `0` and `3`, a link with two components.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The unit circle about the real point `a` of the complex plane, run counterclockwise. -/
def complexCircleCurve (a : ℝ) (t : ℝ) : ℂ := a + Complex.exp (t * Complex.I)

/-- The velocity of the circle at the parameter `t` is `i exp (i t)`. -/
theorem hasDerivAt_complexCircleCurve (a t : ℝ) :
    HasDerivAt (complexCircleCurve a) (Complex.exp (t * Complex.I) * Complex.I) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  exact (HasDerivAt.cexp h1).const_add (a : ℂ)

/-- At the parameter `0` the velocity of each of the circles is `i`. -/
theorem deriv_complexCircleCurve_zero (a : ℝ) : deriv (complexCircleCurve a) 0 = Complex.I := by
  rw [(hasDerivAt_complexCircleCurve a 0).deriv]
  simp

/-- The function `t ↦ exp (i t)` is smooth. -/
theorem contDiff_exp_mul_I : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The function `t ↦ exp (i t)` has period `2π`. -/
theorem periodic_exp_mul_I :
    Function.Periodic (fun t : ℝ => Complex.exp (t * Complex.I)) (2 * Real.pi) := by
  intro t
  have h : ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I = t * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  simp only [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The circles are smooth curves. -/
theorem contDiff_complexCircleCurve (a : ℝ) : ContDiff ℝ ∞ (complexCircleCurve a) :=
  contDiff_const.add contDiff_exp_mul_I

/-- The circles have period `2π`. -/
theorem periodic_complexCircleCurve (a : ℝ) :
    Function.Periodic (complexCircleCurve a) (2 * Real.pi) := fun t =>
  congrArg (fun z : ℂ => (a : ℂ) + z) (periodic_exp_mul_I t)

/-- The velocity of a circle vanishes nowhere. -/
theorem deriv_complexCircleCurve_ne_zero (a t : ℝ) : deriv (complexCircleCurve a) t ≠ 0 := by
  rw [(hasDerivAt_complexCircleCurve a t).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero

/-- A circle is injective modulo its period. -/
theorem complexCircleCurve_injective {a s t : ℝ}
    (h : complexCircleCurve a s = complexCircleCurve a t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := add_left_cancel h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨k, ?_⟩
  have h2 := congrArg Complex.im hk
  simp at h2
  linarith

/-- Unit circles whose centres are more than two apart are disjoint. -/
theorem complexCircleCurve_ne {a b : ℝ} (hab : 2 < |a - b|) (s t : ℝ) :
    complexCircleCurve a s ≠ complexCircleCurve b t := by
  intro h
  have h1 : ((a - b : ℝ) : ℂ) = Complex.exp (t * Complex.I) - Complex.exp (s * Complex.I) := by
    have : (a : ℂ) + Complex.exp (s * Complex.I) = b + Complex.exp (t * Complex.I) := h
    push_cast
    linear_combination this
  have h2 : ‖((a - b : ℝ) : ℂ)‖ ≤ 2 := by
    rw [h1]
    calc ‖Complex.exp (t * Complex.I) - Complex.exp (s * Complex.I)‖
        ≤ ‖Complex.exp (t * Complex.I)‖ + ‖Complex.exp (s * Complex.I)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

/-- A radial field `ε exp (i t)` with `ε` not purely imaginary is nowhere a real multiple of the
velocity of a circle. -/
theorem radial_ne_smul_deriv_complexCircleCurve {ε : ℂ} (hε : ε.re ≠ 0) (a t c : ℝ) :
    ε * Complex.exp (t * Complex.I) ≠ c • deriv (complexCircleCurve a) t := by
  rw [(hasDerivAt_complexCircleCurve a t).deriv]
  intro h
  have h1 : (ε - c * Complex.I) * Complex.exp (t * Complex.I) = 0 := by
    rw [Complex.real_smul] at h
    linear_combination h
  have h2 : ε = c * Complex.I := by
    have := (mul_eq_zero.1 h1).resolve_right (Complex.exp_ne_zero _)
    linear_combination this
  apply hε
  rw [h2]
  simp

/-- The unit circle in the complex plane, as a knot. -/
def complexCircle : Link 𝓘(ℝ, ℂ) ℂ 1 :=
  Link.ofContDiff (fun _ => complexCircleCurve 0) (fun _ => contDiff_complexCircleCurve 0)
    (fun _ => periodic_complexCircleCurve 0) (fun _ => deriv_complexCircleCurve_ne_zero 0)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, complexCircleCurve_injective h⟩)

/-- The unit circles with centres `0` and `3` in the complex plane, as a link with two
components. -/
def complexCircles : Link 𝓘(ℝ, ℂ) ℂ 2 :=
  Link.ofContDiff (fun i => complexCircleCurve (3 * ((i : ℕ) : ℝ)))
    (fun _ => contDiff_complexCircleCurve _) (fun _ => periodic_complexCircleCurve _)
    (fun _ => deriv_complexCircleCurve_ne_zero _)
    (fun i j s t h => by
      have hij : i = j := by
        by_contra hne
        have hab : (2 : ℝ) < |3 * ((i : ℕ) : ℝ) - 3 * ((j : ℕ) : ℝ)| := by
          fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;> norm_num
        exact complexCircleCurve_ne hab s t h
      subst hij
      exact ⟨rfl, complexCircleCurve_injective h⟩)

end Knot

end
