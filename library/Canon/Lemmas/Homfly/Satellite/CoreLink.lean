/-
The core circle of the thickened annulus as a framed knot.
-/
import Canon.Braid.Closure
import Canon.Homfly.BallSkein
import Canon.Knot.Framed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The core circle as a framed knot

## Main definitions

* `Homfly.coreLink σ a b`: the circle of radius `3 / 2` at height `0`, run counterclockwise or
  clockwise, framed by `a` times the vertical vector plus `b` times its velocity.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Braid.ClosedBraid (cyl)

/-- The velocity of the counterclockwise core circle at the angle `θ`. -/
def coreVelocity (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0]

/-- The derivative of the core circle run at the speed `c`. -/
theorem hasDerivAt_core (c t : ℝ) :
    HasDerivAt (fun t => cyl (3 / 2, 0) (c * t)) (c • coreVelocity (c * t)) t := by
  have hl : HasDerivAt (fun t : ℝ => c * t) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · exact (hl.cos.const_mul _).congr_deriv (by simp [coreVelocity]; ring)
  · exact (hl.sin.const_mul _).congr_deriv (by simp [coreVelocity]; ring)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [coreVelocity])

/-- The velocity of the core circle has no vertical part and does not vanish. -/
theorem coreVelocity_ne_zero (θ : ℝ) : coreVelocity θ ≠ 0 := fun h => by
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  simp [coreVelocity] at h0 h1
  have := Real.sin_sq_add_cos_sq θ
  rw [h0, h1] at this
  norm_num at this

/-- Core points are equal only for angles that differ by whole turns. -/
theorem cyl_core_inj {s t : ℝ} (h : cyl (3 / 2, 0) s = cyl (3 / 2, 0) t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
  simp [cyl] at h0 h1
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
  exact ⟨k, hk.trans (mul_comm _ _)⟩

/-- The core circle, run counterclockwise for `σ = 1` and clockwise for `σ = -1`, framed by `a`
times the vertical vector plus `b` times the counterclockwise velocity. -/
def coreLink (σ : ℤˣ) (a : ℝˣ) (b : ℝ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toFun _ t := cyl (3 / 2, 0) (((σ : ℤ) : ℝ) * t)
  contMDiff' _ := by
    rw [contMDiff_iff_contDiff, contDiff_euclidean]
    intro k
    fin_cases k <;> simp [cyl] <;> fun_prop
  periodic' _ t := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> ext k <;> fin_cases k <;> simp [cyl, mul_add, ← sub_eq_add_neg]
  mfderiv_ne_zero' _ t h := by
    rw [mfderiv_eq_fderiv] at h
    have h' := congrArg (fun l : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => l 1) h
    simp only [(hasDerivAt_core _ t).hasFDerivAt.fderiv] at h'
    replace h' : (1 : ℝ) • ((σ : ℤ) : ℝ) • coreVelocity (((σ : ℤ) : ℝ) * t) = 0 := h'
    rw [one_smul, smul_eq_zero] at h'
    exact h'.elim (fun h => σ.ne_zero (by exact_mod_cast h)) (coreVelocity_ne_zero _)
  injective' i j s t h := by
    refine ⟨Subsingleton.elim _ _, ?_⟩
    obtain ⟨k, hk⟩ := cyl_core_inj h
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨k, by simpa using hk⟩
    · exact ⟨-k, by push_cast at hk ⊢; linarith⟩
  framing _ t := (a : ℝ) • vertical + b • coreVelocity (((σ : ℤ) : ℝ) * t)
  contDiff_framing' _ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [coreVelocity, vertical] <;> fun_prop
  periodic_framing' _ t := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> ext k <;> fin_cases k <;>
      simp [coreVelocity, mul_add, ← sub_eq_add_neg]
  not_tangent' _ t c h := by
    rw [(hasDerivAt_core _ t).deriv] at h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp [coreVelocity, vertical] at this

/-- Its components are the core circle. -/
theorem coreLink_toFun (σ : ℤˣ) (a : ℝˣ) (b : ℝ) (i : Fin 1) (t : ℝ) :
    (coreLink σ a b).toFun i t = cyl (3 / 2, 0) (((σ : ℤ) : ℝ) * t) :=
  rfl

/-- Its framing. -/
theorem coreLink_framing (σ : ℤˣ) (a : ℝˣ) (b : ℝ) (i : Fin 1) (t : ℝ) :
    (coreLink σ a b).framing i t = (a : ℝ) • vertical + b • coreVelocity (((σ : ℤ) : ℝ) * t) :=
  rfl

end Homfly
