/-
The time at which a turning point of the circle takes a value.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The time of a point that turns around the circle

A smooth map to the circle has a time in the half-open unit interval at which a point that starts
from a fixed value and turns once around the circle takes the value of the map.  Off the fibre over
the starting point the time is smooth.

## Main results

* `FurtherTheorems.FibredClass.exists_time`: the time and its smoothness.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace FurtherTheorems.FibredClass

/-- The time in the unit interval at which a point that turns once around the circle takes the value
of a smooth map. -/
theorem exists_time {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f : N → Circle}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) (b : Circle) :
    ∃ τ : N → ℝ, (∀ y, 0 < τ y ∧ τ y ≤ 1 ∧ f y = b * Circle.exp (2 * π * τ y)) ∧
      (∀ y t, 0 < t → t ≤ 1 → f y = b * Circle.exp (2 * π * t) → τ y = t) ∧
      ContMDiffOn I 𝓘(ℝ) ∞ τ {y | f y ≠ b} := by
  have hπ := Real.two_pi_pos
  have hexp : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  set τ : N → ℝ := fun y => (Complex.arg (-(f y / b) : Circle) + π) / (2 * π) with hτdef
  have hτ : ∀ y, 0 < τ y ∧ τ y ≤ 1 ∧ f y = b * Circle.exp (2 * π * τ y) := fun y => by
    refine ⟨div_pos (by linarith [Complex.neg_pi_lt_arg (-(f y / b) : Circle)]) hπ,
      (div_le_one hπ).2 (by linarith [Complex.arg_le_pi (-(f y / b) : Circle)]), ?_⟩
    rw [hτdef, mul_div_cancel₀ _ hπ.ne', Circle.exp_add, hexp, Circle.exp_arg, neg_mul_neg,
      mul_one, mul_div_cancel]
  refine ⟨τ, hτ, fun y t h0 h1 h => ?_, fun y hy => ?_⟩
  · obtain ⟨h2, h3, h4⟩ := hτ y
    rw [h4, mul_right_inj] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have h5 : τ y = t + m := by nlinarith
    have h6 : m = 0 := by
      have h7 : (m : ℝ) < 1 := by linarith
      have h8 : (-1 : ℝ) < m := by linarith
      norm_cast at h7 h8
      omega
    rw [h5, h6, Int.cast_zero, add_zero]
  · have hslit : ((-(f y / b) : Circle) : ℂ) ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hy ?_, Circle.coe_ne_zero _⟩
      have h1 := Circle.exp_arg (-(f y / b))
      rw [h, hexp, neg_inj] at h1
      exact div_eq_one.1 h1.symm
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ((Complex.log (-(z / b))).im + π) / (2 * π))
        (f y : ℂ) := by
      have h2 : ContDiffAt ℝ ∞ Complex.log (-((f y : ℂ) / b)) :=
        (Complex.contDiffAt_log (by simpa using hslit)).restrict_scalars ℝ
      exact ((Complex.imCLM.contDiff.contDiffAt.comp _ (h2.comp (f y : ℂ)
        ((contDiffAt_id.div_const _).neg))).add contDiffAt_const).div_const _
    refine ((h1.comp_contMDiffAt (f := fun y => (f y : ℂ)) (hf y)).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)).contMDiffWithinAt
    simp [hτdef, Complex.log_im]

end FurtherTheorems.FibredClass
