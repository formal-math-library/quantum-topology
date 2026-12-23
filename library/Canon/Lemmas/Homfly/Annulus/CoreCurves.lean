/-
The curve at the core of the annulus.
-/
import Canon.Homfly.SurfaceSkein
import Canon.Lemmas.Homfly.Satellite.CoreLink
import Canon.Lemmas.Knot.PlaneCurves

/-!
# The core curve of the annulus

* `Homfly.isSurfaceTangle_core`: the circle of radius `3 / 2` at height `0` with the vertical
  field is a framed link over the annulus `1 ≤ ‖w‖ ≤ 2`.
-/

noncomputable section

namespace Homfly

open Set Metric
open scoped ContDiff
open Braid.ClosedBraid (cyl)

/-- The circle of radius `3 / 2` at height `0`, run counterclockwise, with the vertical field, is a
framed link over the annulus. -/
theorem isSurfaceTangle_core :
    IsSurfaceTangle (closedBall (0 : ℂ) 2 \ ball 0 1) ∅ ∅
      ⟨0, 1, Fin.elim0, fun _ => (fun t => cyl (3 / 2, 0) (2 * Real.pi * t), fun _ => vertical)⟩ := by
  refine ⟨fun i => i.elim0, fun j => ⟨?_, contDiff_const, ?_, fun _ => rfl, fun t => ⟨?_, ?_⟩⟩,
    fun i => i.elim0, fun j j' t ht t' ht' h => ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j t => ?_, by simp, by simp, fun i => i.elim0⟩
  · rw [contDiff_euclidean]
    intro k
    fin_cases k <;> simp [cyl] <;> fun_prop
  · intro t
    ext k
    fin_cases k <;> simp [cyl, mul_add]
  · show deriv (fun t => cyl (3 / 2, 0) (2 * Real.pi * t)) t ≠ 0
    rw [(hasDerivAt_core _ t).deriv]
    exact smul_ne_zero Real.two_pi_pos.ne' (coreVelocity_ne_zero _)
  · intro a h
    replace h : vertical = a • deriv (fun t => cyl (3 / 2, 0) (2 * Real.pi * t)) t := h
    rw [(hasDerivAt_core _ t).deriv] at h
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp [coreVelocity, vertical] at this
  · obtain ⟨m, hm⟩ := cyl_core_inj h
    have h1 : t - t' = m := by
      have := Real.pi_pos
      nlinarith
    have hlt : |(m : ℝ)| < 1 := by
      rw [← h1, abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    subst this
    simpa [sub_eq_zero] using h1
  · rw [thickening, mem_preimage, Knot.PlaneCurve.interior_annulus one_pos two_pos]
    have e : ‖shadow (cyl (3 / 2, 0) (2 * Real.pi * t))‖ = 3 / 2 := by
      rw [Complex.norm_def, Complex.normSq_apply,
        show (shadow (cyl (3 / 2, 0) (2 * Real.pi * t))).re *
            (shadow (cyl (3 / 2, 0) (2 * Real.pi * t))).re +
          (shadow (cyl (3 / 2, 0) (2 * Real.pi * t))).im *
            (shadow (cyl (3 / 2, 0) (2 * Real.pi * t))).im = (3 / 2) ^ 2 by
          simp [cyl, shadow]
          linear_combination (9 / 4 : ℝ) * Real.sin_sq_add_cos_sq (2 * Real.pi * t),
        Real.sqrt_sq (by norm_num)]
    show shadow (cyl (3 / 2, 0) (2 * Real.pi * t)) ∈ _
    simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, e]
    norm_num [mem_ofPred_eq, e]

end Homfly
