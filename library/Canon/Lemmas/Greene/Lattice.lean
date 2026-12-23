import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Reducible and breakable vectors of a lattice

The two properties of a vector of an integral lattice on which the comparison of changemaker
lattices with linear lattices rests, and their invariance under isometries.

## Main definitions

* `Greene.IsReducible B v`: `v` is a sum of two nonzero vectors of non-negative
  pairing.
* `Greene.IsBreakable B v`: `v` is a sum of two vectors of norm at least three
  that pair to `-1`.
-/

namespace Greene

open LinearMap (BilinForm)

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A vector is reducible if it is a sum of two nonzero vectors with non-negative pairing. -/
def IsReducible (B : BilinForm ℤ M) (v : M) : Prop :=
  ∃ x y : M, x ≠ 0 ∧ y ≠ 0 ∧ x + y = v ∧ 0 ≤ B x y

/-- A vector is breakable if it is a sum of two vectors of norm at least three with pairing
`-1`. -/
def IsBreakable (B : BilinForm ℤ M) (v : M) : Prop :=
  ∃ x y : M, x + y = v ∧ 3 ≤ B x x ∧ 3 ≤ B y y ∧ B x y = -1

/-- Irreducibility in the form in which it is used: in a decomposition with non-negative pairing
one of the two parts vanishes. -/
theorem not_isReducible_iff {B : BilinForm ℤ M} {v : M} :
    ¬ IsReducible B v ↔ ∀ x : M, 0 ≤ B x (v - x) → x = 0 ∨ x = v := by
  constructor
  · intro h x hx
    by_contra hc
    rw [not_or] at hc
    exact h ⟨x, v - x, hc.1, sub_ne_zero.2 (Ne.symm hc.2), add_sub_cancel x v, hx⟩
  · rintro h ⟨x, y, hx, hy, rfl, hB⟩
    rcases h x (by simpa using hB) with h0 | h0
    · exact hx h0
    · exact hy (by simpa using h0)

/-- The negative of a reducible vector is reducible. -/
theorem isReducible_neg_iff {B : BilinForm ℤ M} {v : M} :
    IsReducible B (-v) ↔ IsReducible B v := by
  constructor <;> rintro ⟨x, y, hx, hy, h, hB⟩ <;>
    refine ⟨-x, -y, neg_ne_zero.2 hx, neg_ne_zero.2 hy, ?_, by simpa using hB⟩
  · rw [← neg_add, h, neg_neg]
  · rw [← neg_add, h]

/-- The negative of a breakable vector is breakable. -/
theorem isBreakable_neg_iff {B : BilinForm ℤ M} {v : M} :
    IsBreakable B (-v) ↔ IsBreakable B v := by
  constructor <;> rintro ⟨x, y, h, hx, hy, hB⟩ <;>
    refine ⟨-x, -y, ?_, by simpa using hx, by simpa using hy, by simpa using hB⟩
  · rw [← neg_add, h, neg_neg]
  · rw [← neg_add, h]

/-- An isometry preserves reducibility. -/
theorem isReducible_map_iff {B : BilinForm ℤ M} {B' : BilinForm ℤ N} (f : M ≃ₗ[ℤ] N)
    (hf : ∀ x y, B' (f x) (f y) = B x y) {v : M} :
    IsReducible B' (f v) ↔ IsReducible B v := by
  constructor
  · rintro ⟨x, y, hx, hy, h, hB⟩
    refine ⟨f.symm x, f.symm y, by simpa using hx, by simpa using hy, ?_, ?_⟩
    · rw [← map_add, h, f.symm_apply_apply]
    · rw [← hf]; simpa using hB
  · rintro ⟨x, y, hx, hy, rfl, hB⟩
    exact ⟨f x, f y, by simpa using hx, by simpa using hy, (map_add f x y).symm, by rwa [hf]⟩

/-- An isometry preserves breakability. -/
theorem isBreakable_map_iff {B : BilinForm ℤ M} {B' : BilinForm ℤ N} (f : M ≃ₗ[ℤ] N)
    (hf : ∀ x y, B' (f x) (f y) = B x y) {v : M} :
    IsBreakable B' (f v) ↔ IsBreakable B v := by
  constructor
  · rintro ⟨x, y, h, hx, hy, hB⟩
    refine ⟨f.symm x, f.symm y, ?_, ?_, ?_, ?_⟩
    · rw [← map_add, h, f.symm_apply_apply]
    all_goals (rw [← hf]; simpa using by assumption)
  · rintro ⟨x, y, rfl, hx, hy, hB⟩
    exact ⟨f x, f y, (map_add f x y).symm, by rwa [hf], by rwa [hf], by rwa [hf]⟩

end Greene
