/-
Ovals: closed curves drawn by the cosine and the sine of the parameter.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ovals

An oval is a closed curve of three-space whose first coordinate grows with the cosine of the
parameter, whose second coordinate is a multiple of its sine and whose third coordinate sinks with
the sine.

## Main definitions

* `Knot.oval f g c`: an oval.

## Main results

* `Knot.oval_eq_imp`, `Knot.deriv_oval_ne_zero`: ovals are embedded.
* `Knot.ne_smul_deriv_oval`: fields without first coordinate that are not tangent.
-/

noncomputable section

namespace Knot

open scoped ContDiff

/-- A closed curve whose first coordinate is a function of the cosine of the parameter and whose
last one is a function of its sine. -/
def oval (f g : ℝ → ℝ) (c t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[f (Real.cos t), c * Real.sin t, -g (Real.sin t)]

variable {f g : ℝ → ℝ} {c : ℝ}

/-- An oval has period `2 π`. -/
theorem periodic_oval (f g : ℝ → ℝ) (c : ℝ) : Function.Periodic (oval f g c) (2 * Real.pi) :=
  fun t => by simp only [oval, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- An oval is smooth. -/
theorem contDiff_oval (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    ContDiff ℝ ∞ (oval f g c) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  exacts [hf.comp Real.contDiff_cos, contDiff_const.mul Real.contDiff_sin,
    (hg.comp Real.contDiff_sin).neg]

/-- The velocity of an oval. -/
theorem deriv_oval (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (c t : ℝ) :
    deriv (oval f g c) t = !₂[-(Real.sin t * deriv f (Real.cos t)), c * Real.cos t,
      -(Real.cos t * deriv g (Real.sin t))] := by
  refine HasDerivAt.deriv (((PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_pi.2 fun i => ?_))
  fin_cases i
  · exact ((hf _).hasDerivAt.comp t (Real.hasDerivAt_cos t)).congr_deriv (by simp; ring)
  · exact (Real.hasDerivAt_sin t).const_mul c
  · exact ((hg _).hasDerivAt.comp t (Real.hasDerivAt_sin t)).neg.congr_deriv (by simp; ring)

/-- An oval is embedded. -/
theorem oval_eq_imp (hf : ∀ x, 0 < deriv f x) (hg : ∀ x, 0 < deriv g x) {t t' : ℝ}
    (h : oval f g c t = oval f g c t') : ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
    ((strictMono_of_deriv_pos hf).injective h0)
    ((strictMono_of_deriv_pos hg).injective (neg_injective h2)))
  exact ⟨k, by rw [hk]; ring⟩

/-- A criterion for a vector without first coordinate not to be tangent to an oval. -/
theorem ne_smul_deriv_oval (hf : ∀ x, 0 < deriv f x) (hg : ∀ x, 0 < deriv g x) {a b t : ℝ}
    (h : 0 < a * deriv g (Real.sin t) + b * c) (k : ℝ) :
    (!₂[0, a, b] : EuclideanSpace ℝ (Fin 3)) ≠ k • deriv (oval f g c) t := by
  intro e
  rw [deriv_oval (fun x => differentiableAt_of_deriv_ne_zero (hf x).ne')
    (fun x => differentiableAt_of_deriv_ne_zero (hg x).ne')] at e
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  simp at e1 e2
  rw [e1, e2] at h
  nlinarith

/-- An oval is immersed. -/
theorem deriv_oval_ne_zero (hf : ∀ x, 0 < deriv f x) (hg : ∀ x, 0 < deriv g x) (t : ℝ) :
    deriv (oval f g c) t ≠ 0 := by
  intro e
  rw [deriv_oval (fun x => differentiableAt_of_deriv_ne_zero (hf x).ne')
    (fun x => differentiableAt_of_deriv_ne_zero (hg x).ne')] at e
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  simp [(hf _).ne', (hg _).ne'] at e0 e2
  simpa [e0, e2] using Real.sin_sq_add_cos_sq t

end Knot
