/-
The sequences all of whose powers are bounded by a given one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Basic
import Mathlib.Analysis.MeanInequalities

/-!
# Families of numbers below a family

The families of numbers all of whose powers grow at most like a given family are a growth class.

## Main definition

* `FurtherProofs.InstantonKnot.growthBelow C`.

## Main result

* `FurtherProofs.InstantonKnot.summable_mul_of_mem_growthBelow`.
-/

open scoped NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Λ : Type*} {C d : Λ → ℝ≥0}

/-- The families of numbers all of whose powers are bounded by multiples of `1 + C`. -/
def growthBelow (C : Λ → ℝ≥0) : Subalgebra ℝ≥0 (Λ → ℝ≥0) where
  carrier := {d | ∀ n : ℕ, ∃ K : ℝ≥0, ∀ i, d i ^ n ≤ K * (1 + C i)}
  mul_mem' {d e} hd he n := by
    obtain ⟨K, hK⟩ := hd (2 * n)
    obtain ⟨L, hL⟩ := he (2 * n)
    refine ⟨K + L, fun i => ?_⟩
    rw [Pi.mul_apply, mul_pow, add_mul]
    refine le_trans ?_ (add_le_add (hK i) (hL i))
    rw [pow_mul', pow_mul']
    exact (le_mul_of_one_le_left' one_le_two).trans ((mul_assoc _ _ _).symm.trans_le
      (two_mul_le_add_sq _ _))
  add_mem' {d e} hd he n := by
    obtain ⟨K, hK⟩ := hd n
    obtain ⟨L, hL⟩ := he n
    refine ⟨2 ^ (n - 1) * (K + L), fun i => (add_pow_le zero_le zero_le n).trans ?_⟩
    rw [mul_assoc, add_mul]
    exact mul_le_mul_right (add_le_add (hK i) (hL i)) _
  algebraMap_mem' r n := ⟨r ^ n, fun i => le_mul_of_one_le_right' le_self_add⟩

theorem summable_mul_of_mem_growthBelow {c : Λ → ℝ} (hc : Summable fun i => ‖c i‖₊ * (1 + C i))
    (hd : d ∈ growthBelow C) : Summable fun i => ‖c i‖₊ * d i := by
  obtain ⟨K, hK⟩ := hd 1
  refine NNReal.summable_of_le (fun i => ?_) (hc.mul_left K)
  rw [mul_left_comm]
  exact mul_le_mul_right ((pow_one (d i)).symm.trans_le (hK i)) _

end FurtherProofs.InstantonKnot
