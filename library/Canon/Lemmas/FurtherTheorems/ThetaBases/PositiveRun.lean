/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.UpperAlgebras
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors
import Mathlib.Algebra.CharZero.Defs

/-!
# Positive rational functions and runs of mutations of `A_prin`

Over a field of characteristic zero the quotients of two polynomials with positive rational values
at the point `1` are a positive part of the field of rational functions.  The runs of mutations of
`A_prin` keep every positive part, and they keep the coefficients `1`.

## Main statements

* `FurtherTheorems.ThetaBases.isPositivePart_fractionRing`;
* `FurtherTheorems.ThetaBases.principalARun_mem`;
* `FurtherTheorems.ThetaBases.principalARun_inr_eq_one`.
-/

namespace FurtherTheorems.ThetaBases

open Cluster FockGoncharov MvPolynomial

/-- The quotients of polynomials with positive rational values at the point `1`. -/
theorem isPositivePart_fractionRing (k σ : Type*) [Field k] [CharZero k] : IsPositivePart
    {z : FractionRing (MvPolynomial σ k) | ∃ p q : MvPolynomial σ k,
      (∃ a b : ℚ, 0 < a ∧ 0 < b ∧ eval 1 p = a ∧ eval 1 q = b) ∧
        z * algebraMap _ (FractionRing (MvPolynomial σ k)) q = algebraMap _ _ p} := by
  have hne : ∀ {p : MvPolynomial σ k} {a : ℚ}, 0 < a → eval 1 p = a →
      algebraMap _ (FractionRing (MvPolynomial σ k)) p ≠ 0 := fun {p a} ha hp h0 => by
    rw [IsFractionRing.to_map_eq_zero_iff] at h0
    rw [h0, map_zero] at hp
    exact ha.ne' (by exact_mod_cast hp.symm)
  refine ⟨⟨1, 1, ⟨1, 1, one_pos, one_pos, by simp, by simp⟩, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, q, ⟨a, b, ha, -, hp, -⟩, h⟩
    rw [zero_mul] at h
    exact hne ha hp h.symm
  · rintro x y ⟨p, q, ⟨a, b, ha, hb, hp, hq⟩, h⟩ ⟨p', q', ⟨a', b', ha', hb', hp', hq'⟩, h'⟩
    refine ⟨p * q' + p' * q, q * q', ⟨a * b' + a' * b, b * b', by positivity, by positivity,
      by simp [hp, hq, hp', hq'], by simp [hq, hq']⟩, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h, ← h']
    ring
  · rintro x y ⟨p, q, ⟨a, b, ha, hb, hp, hq⟩, h⟩ ⟨p', q', ⟨a', b', ha', hb', hp', hq'⟩, h'⟩
    refine ⟨p * p', q * q', ⟨a * a', b * b', by positivity, by positivity, by simp [hp, hp'],
      by simp [hq, hq']⟩, ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  · rintro x ⟨p, q, ⟨a, b, ha, hb, hp, hq⟩, h⟩
    refine ⟨q, p, ⟨b, a, hb, ha, hq, hp⟩, ?_⟩
    have hx : x ≠ 0 := fun h0 => hne ha hp (by rw [← h, h0, zero_mul])
    rw [← h, inv_mul_cancel_left₀ hx]

variable {K : Type*} [Field K]

theorem _root_.FockGoncharov.IsPositivePart.pow_mem {P : Set K} (hP : IsPositivePart P) {x : K}
    (hx : x ∈ P) (n : ℕ) : x ^ n ∈ P := by
  induction n with
  | zero => simpa using hP.one_mem
  | succ n ih => exact pow_succ x n ▸ hP.mul_mem ih hx

theorem _root_.FockGoncharov.IsPositivePart.prod_mem {P : Set K} (hP : IsPositivePart P)
    {α : Type*} (s : Finset α) {f : α → K} (hf : ∀ i ∈ s, f i ∈ P) : ∏ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hP.one_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hP.mul_mem (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A mutation of `A_prin` keeps a positive part. -/
theorem principalAMutation_mem {P : Set K} (hP : IsPositivePart P) (ε : Matrix I I ℤ) (k : I)
    {z : I ⊕ I → K} (hz : ∀ s, z s ∈ P) (s : I ⊕ I) : principalAMutation ε k z s ∈ P := by
  have hprod : ∀ e : I → ℕ, ∏ j, z (.inl j) ^ e j ∈ P := fun e =>
    hP.prod_mem _ fun j _ => hP.pow_mem (hz _) _
  rcases s with i | i <;> by_cases hi : i = k
  · subst hi
    simp only [principalAMutation, Sum.elim_inl, Function.update_self]
    exact hP.mul_mem (hP.inv_mem (hz _)) (hP.add_mem (hP.mul_mem (hz _) (hprod _)) (hprod _))
  · simpa [principalAMutation, hi] using hz (.inl i)
  · simpa [principalAMutation, hi] using hP.inv_mem (hz (.inr k))
  · simpa [principalAMutation, hi] using hP.mul_mem (hz (.inr i)) (hP.pow_mem (hz (.inr k)) _)

/-- **A run of mutations of `A_prin` keeps a positive part.** -/
theorem principalARun_mem {P : Set K} (hP : IsPositivePart P) (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {z : I ⊕ I → K}, (∀ s, z s ∈ P) → ∀ s, principalARun ε ks z s ∈ P := by
  induction ks with
  | nil => exact fun _ _ h => h
  | cons k ks ih => exact fun ε _ h => ih _ (principalAMutation_mem hP ε k h)

/-- **A run of mutations of `A_prin` keeps coefficients `1`.** -/
theorem principalARun_inr_eq_one (ks : List I) :
    ∀ (ε : Matrix I I ℤ) {z : I ⊕ I → K}, (∀ i, z (.inr i) = 1) →
      ∀ i, principalARun ε ks z (.inr i) = 1 := by
  induction ks with
  | nil => exact fun _ _ h => h
  | cons k ks ih =>
    refine fun ε z h => ih _ fun i => ?_
    by_cases hi : i = k <;> simp [principalAMutation, hi, h]

end FurtherTheorems.ThetaBases
