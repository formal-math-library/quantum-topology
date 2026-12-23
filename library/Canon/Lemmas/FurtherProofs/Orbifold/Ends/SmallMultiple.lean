/-
Multiples of smooth perturbations with small constants.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceRescale

/-!
# Multiples with small constants

The constant in the estimates of a perturbation is small for a small multiple.  The same factor will
do for all perturbations with the same bound.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_forall_smul_bound_le`: the factor.
-/

open scoped NNReal

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **Small multiples have small constants**, for all perturbations with the same bound. -/
theorem SliceTerm.exists_forall_smul_bound_le (M : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) :
    ∃ c : ℝ≥0, 0 < c ∧ c ≤ 1 ∧ ∀ Q : SliceTerm F, Q.IsSmoothTerm → Q.IsBound 0 M →
      ∃ W : SliceTerm F, W.IsSmoothTerm ∧ W.bound ≤ η ∧ W.function = (c : ℝ) • Q.function ∧
        W.toFun = (c : ℝ) • Q.toFun ∧ W.deriv = (c : ℝ) • Q.deriv := by
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ≥0, 0 < t ∧ t ≤ 1 ∧ t * M ≤ η / 2 :=
    ⟨min 1 (η / 2 / (1 + M)), by positivity, min_le_left _ _,
      (mul_le_mul' (min_le_right _ _) le_add_self).trans_eq (div_mul_cancel₀ _ (by positivity))⟩
  obtain ⟨c, hc0, hct, hc⟩ : ∃ c : ℝ≥0, 0 < c ∧ c ≤ t ^ 3 ∧ c * (M * (1 + t⁻¹) ^ 2) ≤ η / 2 :=
    ⟨min (t ^ 3) (η / 2 / (1 + M * (1 + t⁻¹) ^ 2)), by positivity, min_le_left _ _,
      (mul_le_mul' (min_le_right _ _) le_add_self).trans_eq (div_mul_cancel₀ _ (by positivity))⟩
  have hle {n : ℕ} (hn : n ≤ 3) : ‖(c : ℝ)‖₊ ≤ t ^ n := by
    rw [NNReal.nnnorm_eq]
    exact hct.trans (pow_le_pow_of_le_one zero_le ht1 hn)
  refine ⟨c, hc0, hct.trans (pow_le_one₀ zero_le ht1), fun Q hQ hM => ?_⟩
  obtain ⟨W, hW, hb, -, h1⟩ := exists_rescale hQ ht0 ((hle (by norm_num)).trans_eq (pow_one t))
    (hle (by norm_num)) (hle le_rfl)
  refine ⟨W, hW, (hb 0 M M hM hM).bound_le.trans ?_, h1⟩
  rw [NNReal.nnnorm_eq, mul_assoc, ← add_halves η]
  exact add_le_add ht hc

end FurtherProofs.Orbifold
