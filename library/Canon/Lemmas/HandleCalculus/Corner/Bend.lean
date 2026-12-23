/-
Bending the plane at a point by a family of angle changes.
-/
import Canon.Lemmas.HandleCalculus.Corner.AngleFamily
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bending the plane

An angle family gives the homeomorphism of the plane which keeps the norm and changes the
angle of the point of radius `r` by the member at `log r`.  It is a diffeomorphism off the origin
and the identity far away.

* `HandleCalculus.AngleFamily.bend`: the map.
-/

open Set Function Complex
open scoped ContDiff Real Topology

noncomputable section

namespace HandleCalculus.AngleFamily

variable (P Q : AngleFamily)

/-- Keep the norm, change the angle by the member of the family at the logarithm of the norm. -/
def bend (z : ℂ) : ℂ := (‖z‖ : ℂ) * Complex.exp ((P (Real.log ‖z‖, z.arg) : ℝ) * I)

theorem norm_bend (z : ℂ) : ‖P.bend z‖ = ‖z‖ := by
  rw [bend, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]

@[simp] theorem bend_zero : P.bend 0 = 0 := by simp [bend]

/-- The map in polar coordinates, with any choice of the angle. -/
theorem bend_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    P.bend (r * Complex.exp (θ * I)) =
      r * Complex.exp ((P (Real.log r, θ) : ℝ) * I) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hn : ‖(r : ℂ) * Complex.exp (θ * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
  rw [bend, hn]
  obtain ⟨n, hn'⟩ : ∃ n : ℤ, ((r : ℂ) * Complex.exp (θ * I)).arg = θ + n * (2 * π) := by
    have h := (Complex.exp_eq_exp_iff_exists_int
      (x := ((((r : ℂ) * Complex.exp (θ * I)).arg : ℝ) : ℂ) * I) (y := (θ : ℂ) * I)).1 ?_
    · obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      simpa using congrArg Complex.im hn
    · have h := Complex.norm_mul_exp_arg_mul_I ((r : ℂ) * Complex.exp (θ * I))
      rw [hn] at h
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') h
  rw [hn', P.add_int_mul]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨n, by push_cast; ring⟩

theorem bend_bend (z : ℂ) : Q.bend (P.bend z) = (P.trans Q).bend z :=
  Q.bend_polar (norm_nonneg z) _

/-- For large norm nothing moves. -/
theorem exists_bend_eq_self : ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → P.bend z = z := by
  obtain ⟨b, hb⟩ := P.eventually_id
  refine ⟨Real.exp b, Real.exp_pos b, fun z hz => ?_⟩
  rw [bend, hb _ ((Real.le_log_iff_exp_le ((Real.exp_pos b).trans_le hz)).2 hz)]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem symm_bend_bend (z : ℂ) : P.symm.bend (P.bend z) = z := by
  rw [bend_bend, bend, trans_apply, symm_apply_apply]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem bend_symm_bend (z : ℂ) : P.bend (P.symm.bend z) = z := by
  rw [bend_bend, bend, trans_apply, apply_symm_apply]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Off the origin the map is smooth: there the angle has a smooth local choice. -/
theorem contDiffAt_bend {z₀ : ℂ} (h₀ : z₀ ≠ 0) : ContDiffAt ℝ ∞ P.bend z₀ := by
  have hθ : ContDiffAt ℝ ∞ (fun z : ℂ => z₀.arg + (z / z₀).arg) z₀ := by
    have e : (fun z : ℂ => z₀.arg + (z / z₀).arg) =
        fun z => z₀.arg + Complex.imCLM (Complex.log (z / z₀)) := by
      funext z
      simp [Complex.log_im]
    rw [e]
    refine contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z₀ ?_)
    exact ((Complex.contDiffAt_log (by rw [div_self h₀]; simp)).restrict_scalars ℝ).comp z₀
      (contDiffAt_id.div_const z₀)
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z₀ := contDiffAt_norm ℝ h₀
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ) *
      Complex.exp ((P (Real.log ‖z‖, z₀.arg + (z / z₀).arg) : ℝ) * I)) z₀ :=
    (ofRealCLM.contDiff.contDiffAt.comp z₀ hn).mul
      (((ofRealCLM.contDiff.contDiffAt.comp z₀
        (P.contDiff.contDiffAt.comp z₀ ((hn.log (norm_ne_zero_iff.2 h₀)).prodMk hθ))).mul
          contDiffAt_const).cexp)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  show P.bend z = _
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e : z = (‖z‖ : ℂ) * Complex.exp (((z₀.arg + (z / z₀).arg : ℝ) : ℂ) * I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z₀
    have h2 := Complex.norm_mul_exp_arg_mul_I (z / z₀)
    have h3 : ((‖z‖ : ℝ) : ℂ) = ((‖z₀‖ : ℝ) : ℂ) * ((‖z / z₀‖ : ℝ) : ℂ) := by
      rw [← ofReal_mul, ← norm_mul, mul_div_cancel₀ z h₀]
    rw [h3, ofReal_add, add_mul, Complex.exp_add,
      mul_mul_mul_comm, h1, h2, mul_div_cancel₀ z h₀]
  conv_lhs => rw [e]
  exact P.bend_polar (norm_nonneg z) _

theorem continuous_bend : Continuous P.bend := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, P.bend_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_bend]
    exact tendsto_norm_zero
  · exact (P.contDiffAt_bend hz).continuousAt

end HandleCalculus.AngleFamily

end
