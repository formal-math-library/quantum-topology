/-
Cut-offs on some of the ends of a Riemannian orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction

/-!
# Cut-offs on some of the ends

A smooth function of the time on some of the ends of an orbifold is extended by one.  So sections
are cut off on these ends alone, and the slope of the cut-offs does not depend on the time at which
this happens.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsExhaustion.exists_partialCutoff`: the cut-offs.
-/

open scoped Topology
open Set
open FurtherProofs.PropertyP (contDiff_stepCutoff deriv_stepCutoff_eq_zero
  exists_bound_deriv_stepCutoff stepCutoff stepCutoff_eq_one stepCutoff_eq_zero stepCutoff_le_one
  stepCutoff_nonneg)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {τ : X → ℝ}

/-- **Cut-offs on some of the ends**, which make up the set `O`. -/
theorem MetricFrame.IsExhaustion.exists_partialCutoff (h : T.IsExhaustion τ) {O : Set X}
    (hO : IsOpen O) (hO' : IsOpen ({x | 0 < τ x} \ O)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ r, 0 < r →
      ∃ θ : X → ℝ, IsSmoothFunction I θ ∧ (∀ x, θ x ∈ Icc 0 1) ∧
        (∀ x ∈ O, r + 1 ≤ τ x → θ x = 0) ∧ (∀ x, (x ∈ O → τ x < r) → θ =ᶠ[𝓝 x] fun _ => 1) ∧
          ∀ x i, |T.frameDeriv i θ x| ≤ (O ∩ τ ⁻¹' Icc r (r + 1)).indicator (fun _ => D) x := by
  classical
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨B, hB⟩ := h.exists_bound
  refine ⟨D * |B|, by positivity, fun r hr => ?_⟩
  let θ (x : X) : ℝ := if x ∈ O then stepCutoff r (τ x) else 1
  have h1 {x : X} (hx : x ∈ O → τ x < r) : θ =ᶠ[𝓝 x] fun _ => 1 := by
    by_cases h2 : τ x < r
    · filter_upwards [(isOpen_Iio.preimage h.contMDiff.continuous).mem_nhds h2] with y hy
      exact ite_eq_right_iff.2 fun _ => stepCutoff_eq_one (le_of_lt hy)
    · filter_upwards [hO'.mem_nhds ⟨hr.trans_le (not_lt.1 h2), fun h3 => h2 (hx h3)⟩] with y hy
      exact if_neg hy.2
  have h2 (x : X) : (x ∉ O ∧ θ =ᶠ[𝓝 x] fun _ => 1) ∨
      x ∈ O ∧ θ =ᶠ[𝓝 x] fun y => stepCutoff r (τ y) := by
    by_cases hx : x ∈ O
    · refine .inr ⟨hx, ?_⟩
      filter_upwards [hO.mem_nhds hx] with y hy using if_pos hy
    · exact .inl ⟨hx, h1 fun h => (hx h).elim⟩
  refine ⟨θ, isSmoothFunction_iff.2 fun x => ?_, fun x => ?_, fun x hx hr =>
    (if_pos hx).trans (stepCutoff_eq_zero hr), fun x hx => h1 hx, fun x i => ?_⟩
  · rcases h2 x with ⟨-, h3⟩ | ⟨-, h3⟩
    · exact ((isSmoothFunction_const 1).isSmoothFunctionAt x).congr_of_eventuallyEq h3
    · have h4 : IsSmoothFunction I fun y => stepCutoff r (τ y) :=
        (contDiff_stepCutoff r).contMDiff.comp h.contMDiff
      exact (h4.isSmoothFunctionAt x).congr_of_eventuallyEq h3
  · rcases h2 x with ⟨-, h3⟩ | ⟨-, h3⟩ <;> rw [h3.eq_of_nhds]
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨stepCutoff_nonneg _ _, stepCutoff_le_one _ _⟩
  · rcases h2 x with ⟨hx, h3⟩ | ⟨hx, h3⟩ <;> rw [T.frameDeriv_congr i h3]
    · rw [T.frameDeriv_fun_const, abs_zero]
      exact indicator_nonneg (fun _ _ => by positivity) x
    · rw [h.frameDeriv_comp ((contDiff_stepCutoff r).differentiable (by simp)), abs_mul]
      by_cases h4 : τ x ∈ Icc r (r + 1)
      · rw [indicator_of_mem (show x ∈ O ∩ τ ⁻¹' Icc r (r + 1) from ⟨hx, h4⟩)]
        exact mul_le_mul (hD _ _) ((hB x i).trans (le_abs_self B)) (abs_nonneg _) hD0
      · rw [deriv_stepCutoff_eq_zero h4, abs_zero, zero_mul]
        exact indicator_nonneg (fun _ _ => by positivity) x

end FurtherProofs.Orbifold
