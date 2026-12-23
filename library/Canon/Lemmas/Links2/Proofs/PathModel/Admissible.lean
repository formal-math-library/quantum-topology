import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.Basic
import Canon.Published2.JonesIndex.DimensionValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The admissible parameters of the path model

## Main statements

* `Published2.Links.PathModel.isAdmissible_iff`: the parameters at which the weights of the path
  model stay nonnegative until they vanish are the official values of the dimension,
  `2 cos (π / n)` and the numbers from `2` on.
-/

open Real

namespace Published2.Links.PathModel

open Canon.PathModel

/-- At `2 cos θ` the weights are quotients of sines. -/
theorem weight_two_mul_cos (θ : ℝ) (j : ℕ) :
    weight (2 * cos θ) j * sin θ = sin ((j + 1) * θ) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [weight]
  | one =>
    rw [weight, Nat.cast_one, one_add_one_eq_two, sin_two_mul]
    ring
  | more j h0 h1 =>
    have h := sin_add_sin ((j + 3) * θ) ((j + 1) * θ)
    rw [weight, sub_mul, mul_assoc, h0, h1]
    push_cast
    rw [show (j + 2 + 1) * θ = (j + 3 : ℝ) * θ by ring, eq_comm, ← sub_eq_zero]
    rw [show ((j + 3) * θ + (j + 1) * θ) / 2 = (j + 1 + 1 : ℝ) * θ by ring,
      show ((j + 3) * θ - (j + 1) * θ) / 2 = θ by ring] at h
    linarith

/-- From `2` on the weights increase. -/
theorem one_le_weight {δ : ℝ} (h : 2 ≤ δ) (j : ℕ) :
    1 ≤ weight δ j ∧ weight δ j ≤ weight δ (j + 1) := by
  induction j with
  | zero => exact ⟨le_rfl, by simp only [weight]; linarith⟩
  | succ j ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    simp only [weight]
    nlinarith [ih.1, ih.2]

/-- **The admissible parameters.** The weights of the path model stay nonnegative until they vanish
exactly when the parameter is one of the official values of the dimension. -/
theorem isAdmissible_iff (δ : ℝ) : IsAdmissible δ ↔ δ ∈ Published2.JonesIndex.dimensionValues := by
  constructor
  · intro h
    obtain h2 | h2 := le_or_gt 2 δ
    · exact Or.inr h2
    have hc : 2 * cos (arccos (δ / 2)) = δ := by
      rw [cos_arccos (by linarith [h.pos]) (by linarith)]
      ring
    have h0 : 0 < arccos (δ / 2) := arccos_pos.2 (by linarith)
    have h1 : arccos (δ / 2) < π / 2 := arccos_lt_pi_div_two.2 (by linarith [h.pos])
    generalize arccos (δ / 2) = θ at hc h0 h1
    subst hc
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hex : ∃ n : ℕ, π ≤ n * θ := by
      obtain ⟨n, hn⟩ := exists_nat_ge (π / θ)
      exact ⟨n, (div_le_iff₀ h0).1 hn⟩
    classical
    obtain ⟨n, hn, hlt⟩ : ∃ n : ℕ, π ≤ n * θ ∧ ∀ k < n, k * θ < π :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_le.1 (Nat.find_min hex hk)⟩
    have hn3 : 3 ≤ n := by
      by_contra hlt3
      have : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      nlinarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    refine Or.inl ⟨m + 2, hn3, ?_⟩
    have hpos (i : ℕ) (hi : i ≤ m) : 0 < weight (2 * cos θ) i := by
      refine pos_of_mul_pos_left ?_ hs.le
      rw [weight_two_mul_cos]
      have := hlt (i + 1) (by omega)
      push_cast at this
      exact sin_pos_of_pos_of_lt_pi (by positivity) this
    have hnn := mul_nonneg (h.nonneg m hpos) hs.le
    rw [weight_two_mul_cos] at hnn
    have hl := hlt (m + 1) (by omega)
    push_cast at hnn hn hl
    have he : (m + 2) * θ = π := by
      by_contra hne
      have h3 : 0 < sin ((m + 2) * θ - π) := sin_pos_of_pos_of_lt_pi
        (sub_pos.2 (lt_of_le_of_ne hn (Ne.symm hne))) (by linarith)
      rw [sin_sub_pi] at h3
      rw [show (m + 1 + 1 : ℝ) = m + 2 by ring] at hnn
      linarith
    push_cast
    rw [← he, mul_div_cancel_left₀ _ (by positivity)]
  · rintro (⟨n, hn, rfl⟩ | h2)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h1 : π / n < π / 2 := div_lt_div_of_pos_left pi_pos two_pos (by linarith)
      have hs : 0 < sin (π / n) :=
        sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
      refine ⟨mul_pos two_pos (cos_pos_of_mem_Ioo ⟨?_, h1⟩), fun j hj => ?_⟩
      · exact (neg_neg_of_pos (by positivity)).trans (by positivity)
      · have hjn : j + 2 ≤ n := by
          by_contra hlt
          have h := mul_pos (hj (n - 1) (by omega)) hs
          rw [weight_two_mul_cos, Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel,
            mul_div_cancel₀ _ hn0.ne', sin_pi] at h
          exact lt_irrefl 0 h
        refine nonneg_of_mul_nonneg_left ?_ hs
        rw [weight_two_mul_cos]
        refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
        rw [mul_div_assoc', div_le_iff₀ hn0, mul_comm]
        have : ((j + 1 : ℕ) + 1 : ℝ) ≤ n := by exact_mod_cast hjn
        gcongr
    · exact ⟨two_pos.trans_le h2, fun j _ => zero_le_one.trans (one_le_weight h2 _).1⟩

end Published2.Links.PathModel
