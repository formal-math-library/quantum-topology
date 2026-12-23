/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Planes that meet a ball

The plane `{x | ⟪a, x⟫ = c}` meets a ball about the origin when `|c|` is small enough against the
norm of `a`.

## Main results

* `Published3.Links.exists_norm_le_inner_eq_iff`: the criterion for closed balls.
* `Published3.Links.exists_norm_lt_inner_eq_iff`: the criterion for open balls.
-/

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : E} {c r : ℝ}

/-- The plane `{x | ⟪a, x⟫ = c}` has a point of norm `|c| / ‖a‖`. -/
theorem exists_norm_eq_inner_eq (ha : a ≠ 0) (c : ℝ) :
    ∃ x, ‖x‖ = |c| / ‖a‖ ∧ inner ℝ a x = c := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  refine ⟨(c / ‖a‖ ^ 2) • a, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖a‖)]
    field_simp
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- The plane `{x | ⟪a, x⟫ = c}` meets the closed ball of radius `r` about the origin exactly when
`|c| ≤ r ‖a‖`. -/
theorem exists_norm_le_inner_eq_iff (ha : a ≠ 0) :
    (∃ x, ‖x‖ ≤ r ∧ inner ℝ a x = c) ↔ |c| ≤ r * ‖a‖ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (abs_real_inner_le_norm a x).trans (by
      rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg a))
  · intro h
    obtain ⟨x, hx, hc⟩ := exists_norm_eq_inner_eq ha c
    exact ⟨x, hx.trans_le ((div_le_iff₀ (norm_pos_iff.2 ha)).2 h), hc⟩

/-- The plane `{x | ⟪a, x⟫ = c}` meets the open ball of radius `r` about the origin exactly when
`|c| < r ‖a‖`. -/
theorem exists_norm_lt_inner_eq_iff (ha : a ≠ 0) :
    (∃ x, ‖x‖ < r ∧ inner ℝ a x = c) ↔ |c| < r * ‖a‖ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (abs_real_inner_le_norm a x).trans_lt (by
      rw [mul_comm r]; exact mul_lt_mul_of_pos_left hx (norm_pos_iff.2 ha))
  · intro h
    obtain ⟨x, hx, hc⟩ := exists_norm_eq_inner_eq ha c
    exact ⟨x, hx.trans_lt ((div_lt_iff₀ (norm_pos_iff.2 ha)).2 h), hc⟩

end Published3.Links
