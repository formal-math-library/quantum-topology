/-
Singular discs spanned by null-homotopic closed curves.
-/
import Canon.Lemmas.Surface.LoopHomotopic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Singular discs

A closed curve is freely null-homotopic exactly when it spans a singular disc.

## Main results

* `FurtherProofs.CurveIsotopy.exists_singularDisc`
* `FurtherProofs.CurveIsotopy.loopHomotopic_const_of_singularDisc`
-/

noncomputable section

open Set Function Metric Topology Surface
open scoped Real unitInterval

namespace FurtherProofs.CurveIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- The argument of a point of the circle gives its angle up to whole turns. -/
theorem exists_arg_circleMap (t : ℝ) :
    ∃ m : ℤ, (circleMap 0 1 (2 * π * t)).arg / (2 * π) = t + m := by
  refine ⟨-toIocDiv Real.two_pi_pos (-π) (2 * π * t), ?_⟩
  rw [circleMap_zero, Complex.ofReal_one, one_mul, Complex.arg_exp_mul_I, toIocMod]
  push_cast
  rw [zsmul_eq_mul]
  field_simp
  ring

/-- A null-homotopic closed curve spans a singular disc. -/
theorem exists_singularDisc {γ : ℝ → X} {z : X} (h : LoopHomotopic γ fun _ => z) :
    ∃ f : ℂ → X, ContinuousOn f (closedBall 0 1) ∧ ∀ t, f (circleMap 0 1 (2 * π * t)) = γ t := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  have hint : ∀ u x (m : ℤ), H (u, x + m) = H (u, x) := fun u x m => by
    have : Periodic (fun x => H (u, x)) 1 := hp u
    simpa using this.int_mul m x
  let f : ℂ → X := fun w => H (1 - ‖w‖, w.arg / (2 * π))
  have hpolar : ∀ r : ℝ, 0 ≤ r → ∀ t, f (r * circleMap 0 1 (2 * π * t)) = H (1 - r, t) := by
    intro r hr t
    have hn : ‖(r * circleMap 0 1 (2 * π * t) : ℂ)‖ = r := by simp [abs_of_nonneg hr]
    rcases hr.eq_or_lt with rfl | hr0
    · simp only [f, hn, sub_zero, h1]
    · obtain ⟨m, hm⟩ := exists_arg_circleMap t
      simp only [f, hn, Complex.arg_real_mul _ hr0, hm, hint]
  refine ⟨f, ?_, fun t => ?_⟩
  · let P : I × I → closedBall (0 : ℂ) 1 := fun q => ⟨(q.1 : ℝ) * circleMap 0 1 (2 * π * q.2), by
      simp [abs_of_nonneg q.1.2.1, q.1.2.2]⟩
    have hP : Continuous P := by
      refine Continuous.subtype_mk ?_ _
      unfold circleMap
      fun_prop
    have hPs : Surjective P := by
      rintro ⟨w, hw⟩
      refine ⟨(⟨‖w‖, norm_nonneg w, mem_closedBall_zero_iff.1 hw⟩,
        ⟨Int.fract (w.arg / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
        Subtype.ext ?_⟩
      show (‖w‖ : ℂ) * circleMap 0 1 (2 * π * Int.fract (w.arg / (2 * π))) = w
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
      rw [circleMap_zero, Complex.ofReal_one, one_mul, Int.fract]
      refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊w.arg / (2 * π)⌋, ?_⟩)
      push_cast
      field_simp
      ring
    have hq : IsQuotientMap P := .of_surjective_continuous hPs hP
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    refine (hH.comp (by fun_prop : Continuous fun q : I × I => (1 - (q.1 : ℝ), (q.2 : ℝ)))).congr
      fun q => (hpolar _ q.1.2.1 _).symm
  · have := hpolar 1 zero_le_one t
    simpa [h0] using this

/-- A closed curve that spans a singular disc is null-homotopic. -/
theorem loopHomotopic_const_of_singularDisc {γ : ℝ → X} {f : ℂ → X}
    (hf : ContinuousOn f (closedBall 0 1)) (hγ : ∀ t, f (circleMap 0 1 (2 * π * t)) = γ t) :
    LoopHomotopic γ fun _ => f 0 := by
  let r : ℝ → ℝ := fun u => max 0 (min 1 (1 - u))
  have hr : ∀ u, r u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun q => f (r q.1 * circleMap 0 1 (2 * π * q.2)), hf.comp_continuous ?_ fun q => ?_,
    fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · unfold circleMap
    fun_prop
  · simpa [abs_of_nonneg (hr q.1).1] using (hr q.1).2
  · simp [r, hγ]
  · simp [r]
  · show f (r u * circleMap 0 1 (2 * π * (t + 1))) = f (r u * circleMap 0 1 (2 * π * t))
    rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, periodic_circleMap]

end FurtherProofs.CurveIsotopy
