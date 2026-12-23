/-
Left multiplication on the form part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms

/-!
# Left multiplication on the form part

* `FurtherProofs.PropertyP.norm_formLeft`: left multiplication of the form part multiplies norms.
* `FurtherProofs.PropertyP.isBoundedLinearMap_formLeft`: left multiplication of the form part
  depends linearly on the quaternion.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Left multiplication of the form part multiplies norms. -/
theorem norm_formLeft (s : ℍ[ℝ]) (a : FormSpace) : ‖formLeft s a‖ = ‖s‖ * ‖a‖ := by
  have h : ∀ v : ℍ[ℝ], ‖v‖ ^ 2 = v.re ^ 2 + v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 := fun v => by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [h]
  simp [formLeft]
  ring

theorem norm_formLeft_le (s : ℍ[ℝ]) : ‖formLeft s‖ ≤ ‖s‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => (norm_formLeft s a).le

/-- Left multiplication of the form part depends linearly on the quaternion. -/
theorem isBoundedLinearMap_formLeft : IsBoundedLinearMap ℝ formLeft :=
  IsLinearMap.with_bound
    ⟨fun s t => by
      ext a i : 2
      fin_cases i <;> simp [formLeft] <;> module, fun c s => by
      ext a i : 2
      fin_cases i <;> simp [formLeft] <;> module⟩ 1 fun s => by
    rw [one_mul]
    exact norm_formLeft_le s

end FurtherProofs.PropertyP
