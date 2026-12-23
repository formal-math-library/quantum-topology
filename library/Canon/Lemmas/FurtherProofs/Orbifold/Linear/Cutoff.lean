/-
Cut-offs of square integrable sections over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# Cut-offs of square integrable sections

The product with a cut-off is symmetric, and a section is the limit of its cut-offs.

## Main results

* `FurtherProofs.Orbifold.inner_lpSmul`: the product is symmetric.
* `FurtherProofs.Orbifold.tendsto_lpSmul`: sections are limits of their cut-offs.
-/

open scoped RealInnerProductSpace Topology
open MeasureTheory Filter
open FurtherProofs.PropertyP (norm_sq_eq_integral)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
  {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The product with a cut-off is symmetric. -/
theorem inner_lpSmul {θ : X → ℝ} (hθ : T.IsBoundedCutoff θ) (f g : Lp V 2 T.volume) :
    ⟪lpSmul V hθ f, g⟫ = ⟪f, lpSmul V hθ g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpSmul hθ f, coeFn_lpSmul hθ g] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]

/-- **Sections are limits of their cut-offs.** -/
theorem tendsto_lpSmul {θ : ℕ → X → ℝ} (hθ : ∀ n, T.IsBoundedCutoff (θ n))
    (hb : ∀ n x, |θ n x| ≤ 1) (h1 : ∀ x, ∀ᶠ n in atTop, θ n x = 1) (f : Lp V 2 T.volume) :
    Tendsto (fun n => lpSmul V (hθ n) f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ n, ‖lpSmul V (hθ n) f - f‖ ^ 2 = ∫ x, ‖θ n x • f x - f x‖ ^ 2 ∂T.volume :=
    fun n => norm_sq_eq_integral <| by
      filter_upwards [Lp.coeFn_sub (lpSmul V (hθ n) f) f, coeFn_lpSmul (hθ n) f] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
  have hlim : Tendsto (fun n => ∫ x, ‖θ n x • f x - f x‖ ^ 2 ∂T.volume) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ]
    refine tendsto_integral_of_dominated_convergence (fun x => (2 * ‖f x‖) ^ 2) (fun n => ?_)
      ((Lp.memLp f).norm.const_mul 2).integrable_sq (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (((Lp.memLp (lpSmul V (hθ n) f)).ae_eq (coeFn_lpSmul (hθ n) f)).1.sub
        (Lp.memLp f).1).norm.pow 2
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      rw [norm_smul, Real.norm_eq_abs, two_mul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hb n x)) le_rfl
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 x] with n hn
      rw [hn, one_smul, sub_self, norm_zero, zero_pow two_ne_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at h2
  exact h2.congr fun n => by rw [Function.comp_apply, ← hsq, Real.sqrt_sq (norm_nonneg _)]

end FurtherProofs.Orbifold
