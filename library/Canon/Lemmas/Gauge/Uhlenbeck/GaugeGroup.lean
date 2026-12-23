/-
Consequences of the axioms of a gauge group: exponentials and brackets.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Gauge groups

For a group of unitaries with its Lie algebra in the sense of `Gauge.Uhlenbeck.GaugeGroup` the
exponential of the Lie algebra lies in the group, and the Lie algebra is closed under brackets.

## Main results

* `Gauge.Uhlenbeck.GaugeGroup.exp_mem`: exponentials of the Lie algebra lie in the group.
* `Gauge.Uhlenbeck.GaugeGroup.bracket_mem`: the Lie algebra is closed under brackets.
-/

noncomputable section

namespace Gauge.Uhlenbeck

variable {𝔹 : Type*} [CStarAlgebra 𝔹] {G : Submonoid 𝔹} {𝔤 : Submodule ℝ 𝔹}

/-- The exponential of an element of the Lie algebra lies in the group. -/
theorem GaugeGroup.exp_mem (hG : GaugeGroup G 𝔤) {X : 𝔹} (hX : X ∈ 𝔤) :
    NormedSpace.exp X ∈ G := by
  have h := hG.transport_mem (fun t => NormedSpace.exp (t • X)) (fun _ => X) (by simp)
    continuous_const (fun _ => hX) (fun t => hasDerivAt_exp_smul_const X t) 1
  simpa using h

/-- The Lie algebra is closed under brackets. -/
theorem GaugeGroup.bracket_mem [FiniteDimensional ℂ 𝔹] (hG : GaugeGroup G 𝔤) {X Y : 𝔹}
    (hX : X ∈ 𝔤) (hY : Y ∈ 𝔤) : Y * X - X * Y ∈ 𝔤 := by
  have : FiniteDimensional ℝ 𝔹 := Module.Finite.trans ℂ 𝔹
  set c : ℝ → 𝔹 := fun t => NormedSpace.exp (t • (-X)) * Y * NormedSpace.exp (t • X) with hc
  have hmem : ∀ t, c t ∈ 𝔤 := fun t => by
    have h1 := hG.exp_mem (𝔤.smul_mem t hX)
    have h2 : star (NormedSpace.exp (t • X)) = NormedSpace.exp (t • (-X)) := by
      rw [NormedSpace.star_exp, star_smul, hG.star_eq_neg X hX, star_trivial]
    have h3 := hG.conj_mem _ h1 Y hY
    rwa [h2] at h3
  have hd : HasDerivAt c (Y * X - X * Y) 0 := by
    have h := ((hasDerivAt_exp_smul_const (-X) (0 : ℝ)).mul_const Y).mul
      (hasDerivAt_exp_smul_const X (0 : ℝ))
    rw [hc]
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => rfl)).congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one]
    rw [neg_mul, neg_add_eq_sub]
  refine (Submodule.closed_of_finiteDimensional 𝔤).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards with t
  rw [slope_def_module]
  exact 𝔤.smul_mem _ (𝔤.sub_mem (hmem t) (hmem 0))

end Gauge.Uhlenbeck
