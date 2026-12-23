/-
Admissible parameters of the path model of the Jones projections.
-/
import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.State
import Canon.Published2.JonesIndex.DimensionValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Admissible parameters of the path model

The path model of the Jones projections needs a parameter at which the weights of the vertices stay
nonnegative until they vanish.  These parameters are the values that the dimensions of objects of
C*-tensor categories can take.

## Main results

* `Published2.Links.JonesIndex.isAdmissible_iff`
-/

open Real Canon.PathModel

namespace Published2.Links.JonesIndex

variable {δ : ℝ}

/-- An admissible parameter below `2` is `2 cos (π / n)` for some `n ≥ 3`. -/
theorem exists_eq_two_mul_cos (h : IsAdmissible δ) (h2 : δ < 2) :
    ∃ n : ℕ, 3 ≤ n ∧ δ = 2 * cos (π / n) := by
  have h0 := h.pos
  obtain ⟨θ, hθ, hθ', rfl⟩ : ∃ θ, 0 < θ ∧ θ < π / 2 ∧ δ = 2 * cos θ :=
    ⟨arccos (δ / 2), arccos_pos.2 (by linarith), arccos_lt_pi_div_two.2 (by linarith), by
      rw [cos_arccos (by linarith) (by linarith)]
      ring⟩
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ (by linarith)
  -- the last index at which the multiples of the angle stay below a half turn
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (n + 1 : ℕ) * θ < π ∧ π ≤ (n + 1 + 1 : ℕ) * θ := by
    obtain ⟨m, hm⟩ := exists_nat_ge (π / θ)
    rw [div_le_iff₀ hθ] at hm
    by_contra! hcon
    have : ∀ n : ℕ, (n + 1 : ℕ) * θ < π := fun n => by
      induction n with
      | zero => simpa using by linarith
      | succ n ih => exact hcon n ih
    have := this m
    push_cast at this
    linarith
  have hpos : ∀ i ≤ n, 0 < weight (2 * cos θ) i := fun i hi =>
    pos_of_mul_pos_left (weight_mul_sin θ i ▸ sin_pos_of_pos_of_lt_pi (by positivity)
      (lt_of_le_of_lt (by gcongr) hn)) hsin.le
  have h1 := mul_nonneg (h.nonneg n hpos) hsin.le
  rw [weight_mul_sin] at h1
  have e : (n + 1 + 1 : ℕ) * θ = π := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) hn'
    have := sin_neg_of_neg_of_neg_pi_lt (x := (n + 1 + 1 : ℕ) * θ - 2 * π)
      (by push_cast at hn ⊢; linarith) (by linarith)
    rw [sin_sub_two_pi] at this
    linarith
  refine ⟨n + 1 + 1, ?_, ?_⟩
  · by_contra! hcon
    obtain rfl : n = 0 := by omega
    norm_num at e
    linarith
  · rw [← e, mul_div_cancel_left₀ _ (by positivity)]

/-- **The admissible parameters of the path model are the admissible values of the dimension.** -/
theorem isAdmissible_iff : IsAdmissible δ ↔ δ ∈ Published2.JonesIndex.dimensionValues := by
  refine ⟨fun h => (lt_or_ge δ 2).imp (exists_eq_two_mul_cos h) id, ?_⟩
  rintro (⟨n, hn, rfl⟩ | h)
  · exact isAdmissible_two_mul_cos hn
  · exact isAdmissible_of_two_le h

end Published2.Links.JonesIndex
