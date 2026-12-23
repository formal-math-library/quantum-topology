/-
Maps of class `C²` which are defined on a dense subspace.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Extension
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SecondDifference

/-!
# Extensions of class `C²`

The functions of gauge theory are defined for smooth sections.  Estimates of the derivative and of
its first and second differences extend them to sections of class `L²_1`.

## Main results

* `FurtherProofs.InstantonKnot.exists_contDiff_extension`: the extension.
-/

open scoped NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Extensions of class `C²`.**  Let `f` have the linear derivatives `f' x` on a dense subspace,
bounded and with bounded first and second differences, and a quadratic remainder.  Then it extends
to a map of class `C²` on the whole space. -/
theorem exists_contDiff_extension {e : X →ₗ[ℝ] E} (he : DenseRange e) {f : X → F}
    {f' : X → X →ₗ[ℝ] F} {C : ℝ≥0} (h1 : ∀ x a, ‖f' x a‖ ≤ C * ‖e a‖)
    (h2 : ∀ x a, ‖f (x + a) - f x - f' x a‖ ≤ C * ‖e a‖ ^ 2)
    (h3 : ∀ x b a, ‖f' (x + b) a - f' x a‖ ≤ C * ‖e b‖ * ‖e a‖)
    (h4 : ∀ x b c a, ‖f' (x + b + c) a - f' (x + b) a - f' (x + c) a + f' x a‖ ≤
      C * ‖e b‖ * ‖e c‖ * ‖e a‖) :
    ∃ g : E → F, ContDiff ℝ 2 g ∧ ∀ x, g (e x) = f x := by
  obtain ⟨g, g', hg, hg', hd, -, -, hlip⟩ :=
    PropertyP.exists_differentiable_extension he C.coe_nonneg h1 h2 h3
  have hc : Continuous g' := (LipschitzWith.of_dist_le_mul (K := C) fun x y => by
    simpa only [dist_eq_norm] using hlip x y).continuous
  obtain ⟨D, hD, hD'⟩ := PropertyP.exists_hasFDerivAt_of_secondDifference hc C.coe_nonneg fun x b c => by
    refine he.induction_on₃ (p := fun x b c => ‖g' (x + b + c) - g' (x + b) - g' (x + c) + g' x‖ ≤
      C * ‖b‖ * ‖c‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun x b c => ?_) x b c
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
    refine he.induction_on a (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
    simp only [← map_add, add_apply, sub_apply, hg']
    exact h4 x b c a
  have hDc : Continuous D := (LipschitzWith.of_dist_le_mul (K := C) fun x y => by
    simpa only [dist_eq_norm] using hD' x y).continuous
  exact ⟨g, contDiff_succ_iff_hasFDerivAt.2
    ⟨g', contDiff_one_iff_hasFDerivAt.2 ⟨D, hDc, hD⟩, hd⟩, hg⟩

end FurtherProofs.InstantonKnot
