/-
Series of perturbations of the Chern-Simons function with summable coefficients over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Series

/-!
# Summable coefficients

Generic series of countably many perturbations have summable coefficients `c i`, multiplied by fixed
weights `s i`.  These coefficients form a Banach space.

## Main results

* `FurtherProofs.Orbifold.exists_forall_tsum_le_one`: small coefficients.
* `FurtherProofs.Orbifold.SliceTerm.exists_forall_isSeries_mul`: the series for all coefficients.
-/

open scoped ENNReal NNReal

noncomputable section

namespace FurtherProofs.Orbifold

/-- **Small coefficients** of a series. -/
theorem exists_forall_tsum_le_one {s B : ℕ → ℝ≥0} (hB : Summable fun i => s i * B i) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ c : lp (fun _ : ℕ => ℝ) 1, ‖c‖ < δ →
      ∑' i, ‖c i * s i‖ₑ * B i ≤ 1 := by
  refine ⟨(1 + ∑' i, s i * B i)⁻¹, by positivity, fun c hc => ?_⟩
  have h1 : ‖c‖ₑ ≤ ((1 + ∑' i, s i * B i)⁻¹ : ℝ≥0) := enorm_le_coe.2 hc.le
  calc ∑' i, ‖c i * s i‖ₑ * B i ≤
      ∑' i, (((1 + ∑' i, s i * B i)⁻¹ : ℝ≥0) : ℝ≥0∞) * (s i * B i : ℝ≥0) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [enorm_mul, mul_assoc, ENNReal.coe_mul]
        refine mul_le_mul' (le_trans ?_ h1) (mul_le_mul' (le_of_eq ?_) le_rfl)
        · exact enorm_le_iff_norm_le.2 (lp.norm_apply_le_norm one_ne_zero c i)
        · exact (Real.enorm_eq_ofReal (s i).2).trans ENNReal.ofReal_coe_nnreal
    _ = ((1 + ∑' i, s i * B i)⁻¹ * ∑' i, s i * B i : ℝ≥0) := by
        rw [ENNReal.tsum_mul_left, ENNReal.coe_mul, ENNReal.coe_tsum hB]
    _ ≤ 1 := by
        refine ENNReal.coe_le_one_iff.2 ?_
        rw [inv_mul_le_iff₀ (by positivity), mul_one]
        exact le_add_self

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {R : ℕ → SliceTerm F}

/-- **Series for all summable coefficients.** -/
theorem exists_forall_isSeries_mul {s : ℕ → ℝ≥0} (h : ∀ c : ℕ → ℝ, (∀ i, |c i| ≤ s i) →
    ∃ W : SliceTerm F, W.IsSmoothTerm ∧ IsSeries R c W) :
    ∃ W : lp (fun _ : ℕ => ℝ) 1 → SliceTerm F, ∀ c, (W c).IsSmoothTerm ∧
      IsSeries R (fun i => c i * s i) (W c) := by
  have h0 (c : lp (fun _ : ℕ => ℝ) 1) : 0 < 1 + ‖c‖ := by positivity
  have h1 (c : lp (fun _ : ℕ => ℝ) 1) (i : ℕ) : |c i / (1 + ‖c‖) * s i| ≤ s i := by
    rw [abs_mul, NNReal.abs_eq, abs_div, abs_of_pos (h0 c)]
    refine mul_le_of_le_one_left (s i).2 ((div_le_one (h0 c)).2 ?_)
    exact (lp.norm_apply_le_norm one_ne_zero c i).trans (le_add_of_nonneg_left zero_le_one)
  choose W hW hWc using fun c => h _ (h1 c)
  refine ⟨fun c => (1 + ‖c‖) • W c, fun c => ⟨isSmoothTerm_ofField ((hW c).smul _), ?_⟩⟩
  have h2 (i : ℕ) : c i * s i = (1 + ‖c‖) * (c i / (1 + ‖c‖) * s i) := by
    field_simp [(h0 c).ne']
  refine ⟨fun hA => ?_, fun x hA => ?_, fun x hA ha => ?_⟩
  · exact ((hWc c).hasSum_function hA).mul_left (1 + ‖c‖) |>.congr_fun fun i => by
      rw [h2, mul_assoc]
  · exact ((hWc c).hasSum_toFun x hA).const_smul (1 + ‖c‖) |>.congr_fun fun i => by
      rw [h2, mul_smul]
  · exact ((hWc c).hasSum_deriv x hA ha).const_smul (1 + ‖c‖) |>.congr_fun fun i => by
      rw [h2, mul_smul]

end SliceTerm

end FurtherProofs.Orbifold
