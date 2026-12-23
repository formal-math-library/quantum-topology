/-
Branches of the angle of a non-zero complex number.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Branches of the angle

`HandleCalculus.Stabilising.angle m w` is the angle of `w` in `(m - π, m + π]`: it is smooth off
the ray of the angle `m + π`.
-/

open Complex Set
open scoped Real ContDiff

noncomputable section

namespace HandleCalculus.Stabilising

/-- The point of the unit circle of angle `β`. -/
def dirPoint (β : ℝ) : ℂ := ⟨Real.cos β, Real.sin β⟩

/-- The angle of `w` in the interval `(m - π, m + π]`. -/
def angle (m : ℝ) (w : ℂ) : ℝ := m + (dirPoint (-m) * w).arg

/-- The plane without the closed ray of angle `m + π`. -/
def branchDomain (m : ℝ) : Set ℂ := {w | dirPoint (-m) * w ∈ slitPlane}

theorem dirPoint_eq_exp (β : ℝ) : dirPoint β = exp (β * I) := by
  refine Complex.ext ?_ ?_ <;>
    simp [dirPoint, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem dirPoint_mul (α β : ℝ) : dirPoint α * dirPoint β = dirPoint (α + β) := by
  simp only [dirPoint_eq_exp, ← exp_add, ofReal_add, add_mul]

theorem dirPoint_zero : dirPoint 0 = 1 := by simp [dirPoint_eq_exp]

theorem norm_dirPoint (β : ℝ) : ‖dirPoint β‖ = 1 := by
  rw [dirPoint_eq_exp, norm_exp_ofReal_mul_I]

theorem contDiff_dirPoint : ContDiff ℝ ∞ dirPoint := by
  have h : ContDiff ℝ ∞ fun β : ℝ => exp ((β : ℂ) * I) :=
    (ofRealCLM.contDiff.mul contDiff_const).cexp
  exact (funext dirPoint_eq_exp : dirPoint = _) ▸ h

/-- A number is its norm at its angle. -/
theorem norm_smul_dirPoint_angle (m : ℝ) (w : ℂ) : ‖w‖ • dirPoint (angle m w) = w := by
  have h := norm_mul_exp_arg_mul_I (dirPoint (-m) * w)
  rw [norm_mul, norm_dirPoint, one_mul, ← dirPoint_eq_exp] at h
  rw [angle, ← dirPoint_mul, real_smul, mul_left_comm, h, ← mul_assoc, dirPoint_mul,
    add_neg_cancel, dirPoint_zero, one_mul]

theorem angle_mem_Ioc (m : ℝ) (w : ℂ) : angle m w ∈ Ioc (m - π) (m + π) := by
  have h := arg_mem_Ioc (dirPoint (-m) * w)
  constructor <;> simp only [angle] <;> linarith [h.1, h.2]

/-- The angle of a point given by polar coordinates. -/
theorem angle_smul_dirPoint {m r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioc (m - π) (m + π)) :
    angle m (r • dirPoint β) = β := by
  have e : dirPoint (-m) * (r • dirPoint β) = (r : ℂ) * dirPoint (-m + β) := by
    rw [real_smul, mul_left_comm, dirPoint_mul]
  rw [angle, e, arg_real_mul _ hr, dirPoint_eq_exp, exp_mul_I,
    arg_cos_add_sin_mul_I ⟨by linarith [hβ.1], by linarith [hβ.2]⟩]
  ring

theorem smul_dirPoint_mem_branchDomain {m r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ioo (m - π) (m + π)) : r • dirPoint β ∈ branchDomain m := by
  have ha := angle_smul_dirPoint hr (Ioo_subset_Ioc_self hβ)
  simp only [angle] at ha
  rw [branchDomain, mem_ofPred_eq, mem_slitPlane_iff_arg]
  refine ⟨fun h => ?_, mul_ne_zero ?_ ?_⟩
  · linarith [hβ.2]
  · intro h; simpa [h] using norm_dirPoint (-m)
  · rw [real_smul]
    refine mul_ne_zero (ofReal_ne_zero.2 hr.ne') fun h => ?_
    simpa [h] using norm_dirPoint β

theorem angle_mem_Ioo {m : ℝ} {w : ℂ} (hw : w ∈ branchDomain m) :
    angle m w ∈ Ioo (m - π) (m + π) := by
  refine ⟨(angle_mem_Ioc m w).1, (angle_mem_Ioc m w).2.lt_of_ne fun h => ?_⟩
  simp only [angle, add_right_inj] at h
  exact slitPlane_arg_ne_pi hw h

theorem ne_zero_of_mem_branchDomain {m : ℝ} {w : ℂ} (hw : w ∈ branchDomain m) : w ≠ 0 :=
  fun h => by simp [branchDomain, h] at hw

theorem isOpen_branchDomain (m : ℝ) : IsOpen (branchDomain m) :=
  isOpen_slitPlane.preimage (continuous_const_mul _)

theorem contDiffAt_angle {m : ℝ} {w : ℂ} (hw : w ∈ branchDomain m) :
    ContDiffAt ℝ ∞ (angle m) w := by
  have e : angle m = fun z => m + imCLM (log (dirPoint (-m) * z)) := by
    funext z
    simp [angle, log_im]
  rw [e]
  exact contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp w
    ((((contDiffAt_log hw).restrict_scalars ℝ).comp w (contDiffAt_const.mul contDiffAt_id))))

end HandleCalculus.Stabilising

end
