/-
Exponent sum and permutation of the Garside element, and fractions of positive braids.
-/
import Canon.Lemmas.Braid.Garside
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Exponent sum and permutation of the Garside element, and fractions of positive braids

For the Garside element `Δ_n` of the braid group on `n` strands this file proves:

* `Braid.exists_garside_pow_mul_mem`: every braid becomes positive after multiplication by a
  power of `Δ_n`;

It starts with `Braid.BraidGroup.toPerm_σ_apply_val`, the value at a point of the permutation of
a generator as a single formula by cases that `omega` can work with.
-/

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid

variable {n : ℕ}

/-- A positive braid can be moved across a power of the Garside element and stays positive. -/
theorem exists_garside_pow_mul_eq {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) (j : ℕ) :
    ∃ y ∈ positiveSubmonoid n, garside n ^ j * x = y * garside n ^ j := by
  rw [← genSubmonoid_σNat] at hx
  obtain ⟨y, hy, h⟩ := (artinFamily_σNat n).exists_halfTwist_pow_mul le_rfl j hx
  rw [genSubmonoid_σNat] at hy
  exact ⟨y, hy, by rw [garside_eq_halfTwist, h]⟩

/-- Every positive braid divides a power of the Garside element on the left, with a positive
quotient. -/
theorem exists_mul_eq_garside_pow {x : BraidGroup n} (hx : x ∈ positiveSubmonoid n) :
    ∃ r ∈ positiveSubmonoid n, ∃ j : ℕ, x * r = garside n ^ j := by
  rw [← genSubmonoid_σNat] at hx
  obtain ⟨r, hr, j, h⟩ := (artinFamily_σNat n).exists_mul_eq_pow le_rfl hx
  rw [genSubmonoid_σNat] at hr
  exact ⟨r, hr, j, by rw [garside_eq_halfTwist, h]⟩

/-- Every braid becomes positive after multiplication by a power of the Garside element: each
braid is a negative power of `Δ_n` times a positive braid. -/
theorem exists_garside_pow_mul_mem (β : BraidGroup n) :
    ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n := by
  have h : ∀ β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)),
      ∃ k : ℕ, garside n ^ k * β ∈ positiveSubmonoid n := by
    intro β hβ
    induction hβ using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨0, by rw [pow_zero, one_mul]; exact σ_mem_positiveSubmonoid i⟩
    | one => exact ⟨0, by rw [pow_zero, one_mul]; exact Submonoid.one_mem _⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨b, hb⟩ := ihz
      obtain ⟨y', hy', h⟩ := exists_garside_pow_mul_eq ha b
      refine ⟨b + a, ?_⟩
      have h1 : garside n ^ (b + a) * (y * z) = y' * (garside n ^ b * z) := by
        rw [pow_add, mul_assoc, ← mul_assoc (garside n ^ a), ← mul_assoc (garside n ^ b), h]
        simp only [mul_assoc]
      rw [h1]
      exact Submonoid.mul_mem _ hy' hb
    | inv y _ ihy =>
      obtain ⟨a, ha⟩ := ihy
      obtain ⟨r, hr, j, hj⟩ := exists_mul_eq_garside_pow ha
      obtain ⟨r', hr', h⟩ := exists_garside_pow_mul_eq hr j
      refine ⟨j, ?_⟩
      have h1 : y⁻¹ = r * (garside n ^ j)⁻¹ * garside n ^ a := by
        have h2 : r * (garside n ^ j)⁻¹ = (garside n ^ a * y)⁻¹ := by
          rw [eq_comm, inv_eq_iff_mul_eq_one, ← mul_assoc, hj, mul_inv_cancel]
        rw [h2, mul_inv_rev, inv_mul_cancel_right]
      have h3 : garside n ^ j * y⁻¹ = r' * garside n ^ a := by
        rw [h1, ← mul_assoc, ← mul_assoc, h, mul_inv_cancel_right]
      rw [h3]
      exact Submonoid.mul_mem _ hr' (Submonoid.pow_mem _ (garside_mem_positiveSubmonoid n) a)
  exact h β (by rw [BraidGroup.closure_range_σ]; exact Subgroup.mem_top β)

end FurtherProofs.RationalSurgery.Braid
