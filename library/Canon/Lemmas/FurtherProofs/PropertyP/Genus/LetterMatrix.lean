/-
The numbers of chains of solutions on the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NextSigns
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four further insertions

The solutions on a space with a neck of genus two are chains of solutions with one insertion each.
The term on the neck between two of them has one of two signs.  Each solution with one insertion
runs from a critical point to the next one, and the numbers of these solutions are the entries of
matrices.  The numbers of the chains do not depend on the signs of the terms.  If the sign changes
at every insertion, then four insertions lead back to the same critical point, and multiply the
number by a product of four entries.  So do four insertions without a change of the sign.

## Main definition

* `FurtherProofs.PropertyP.turnedCycle`: the product of four entries.

## Main results

* `FurtherProofs.PropertyP.eq_turnedCycle_mul`
* `FurtherProofs.PropertyP.four_ne_zero_of_zero_ne_zero`
-/

open Finset Function

namespace FurtherProofs.PropertyP

variable {M : ℤˣ → ℤˣ → Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ}

variable (M) in
/-- The product of the entries along the cycle of four steps with the first sign `s`, if the sign of
the term changes at every step. -/
def turnedCycle (s : ℤˣ) : ℤ := ∏ σ, ∏ r, M σ (-σ) ![s, s, r] (nextSigns σ (-σ) ![s, s, r])

variable (hM : ∀ σ σ' p q, M σ σ' p q ≠ 0 → p 1 = p 0 ∧ q = nextSigns σ σ' p)
include hM

private theorem mul_apply_eq (σ σ' : ℤˣ) (M' : Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ)
    (p q : Fin 3 → ℤˣ) :
    (M σ σ' * M') p q = M σ σ' p (nextSigns σ σ' p) * M' (nextSigns σ σ' p) q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (nextSigns σ σ' p)]
  · intro r _ hr
    rw [not_ne_iff.1 fun h => hr (hM σ σ' p r h).2, zero_mul]
  · simp

private theorem apply_eq_zero {σ σ' : ℤˣ} {p : Fin 3 → ℤˣ} (hp : p 1 ≠ p 0) (q : Fin 3 → ℤˣ) :
    M σ σ' p q = 0 := not_ne_iff.1 fun h => hp (hM _ _ _ _ h).1

/-- Four steps without a change of the sign multiply the matrix by a constant. -/
private theorem pow_add_five_eq_smul (m : ℕ) :
    M 1 1 ^ (m + 5) = (∏ p with p 1 = p 0, M 1 1 p (nextSigns 1 1 p)) • M 1 1 ^ (m + 1) := by
  let n := nextSigns 1 1
  have h1 : ∀ p : Fin 3 → ℤˣ, p 1 = p 0 → n (n (n (n p))) = p ∧
      (univ.filter fun p : Fin 3 → ℤˣ => p 1 = p 0) = {p, n p, n (n p), n (n (n p))} ∧
      p ∉ ({n p, n (n p), n (n (n p))} : Finset (Fin 3 → ℤˣ)) ∧
      n p ∉ ({n (n p), n (n (n p))} : Finset (Fin 3 → ℤˣ)) ∧ n (n p) ≠ n (n (n p)) := by
    decide
  rw [show m + 5 = 5 + m by ring, show m + 1 = 1 + m by ring, pow_add, pow_add, pow_one,
    ← Matrix.smul_mul]
  congr 1
  ext p q
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hp : p 1 = p 0
  · obtain ⟨h3, h4, h5, h6, h7⟩ := h1 p hp
    rw [h4, prod_insert h5, prod_insert h6, prod_pair h7, pow_succ', mul_apply_eq hM, pow_succ',
      mul_apply_eq hM, pow_succ', mul_apply_eq hM, pow_succ', mul_apply_eq hM, pow_one]
    change _ * (_ * (_ * (_ * M 1 1 (n (n (n (n p)))) q))) = _
    rw [h3]
    ring
  · rw [pow_succ', mul_apply_eq hM, apply_eq_zero hM hp, apply_eq_zero hM hp, zero_mul, mul_zero]

/-- **Four steps with a change of the sign** multiply the rows by constants. -/
theorem turned_pow_mul_apply {M' : Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ} {p q : Fin 3 → ℤˣ}
    (hp : p 1 ≠ p 0 → M' p q = 0) (k : ℕ) :
    ((M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ k * M') p q =
      turnedCycle M (p 0) ^ k * M' p q := by
  have h2 : (univ : Finset ℤˣ) = {1, -1} := by decide
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    by_cases h3 : p 1 = p 0
    · obtain ⟨s, r, rfl⟩ : ∃ s r, p = ![s, s, r] :=
        ⟨p 0, p 2, by ext i; fin_cases i <;> simp [h3]⟩
      have h4 : nextSigns (-1) 1 (nextSigns 1 (-1) (nextSigns (-1) 1 (nextSigns 1 (-1)
          ![s, s, r]))) = ![s, s, r] := by
        clear hp ih h3
        decide +revert
      rw [mul_apply_eq hM, mul_apply_eq hM, mul_apply_eq hM, mul_apply_eq hM, h4, ih, pow_succ',
        turnedCycle, h2, prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or r with rfl | rfl <;>
        · simp [nextSigns]
          ring
    · rw [hp h3, mul_zero, mul_apply_eq hM, apply_eq_zero hM h3, zero_mul]

variable {A : Type*} {t : Finset A} {η : A → ℤ} {left right : A → Fin 3 → ℤˣ} {n : ℕ → ℤ}

/-- The numbers of words without a change of the sign after words with changes satisfy a recurrence
relation. -/
private theorem turned_recurrence {M' : Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ} {m : ℕ}
    (hM' : ∀ a ∈ t, left a 1 ≠ left a 0 → M' (left a) (right a) = 0)
    (hn : ∀ k, n (m + 4 * k) = ∑ a ∈ t, η a *
      ((M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ k * M') (left a) (right a)) :
    n (m + 8) - (turnedCycle M 1 + turnedCycle M (-1)) * n (m + 4) +
      turnedCycle M 1 * turnedCycle M (-1) * n m = 0 := by
  have h1 : ∀ k, n (m + 4 * k) = ∑ a ∈ t, η a * (turnedCycle M (left a 0) ^ k *
      M' (left a) (right a)) := fun k => (hn k).trans <| sum_congr rfl fun a ha => by
    rw [turned_pow_mul_apply hM (hM' a ha)]
  rw [show m + 8 = m + 4 * 2 by rfl, show m + 4 = m + 4 * 1 by rfl, h1, h1,
    show n m = n (m + 4 * 0) by rfl, h1, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun a _ => ?_
  rcases Int.units_eq_one_or (left a 0) with h | h <;> rw [h] <;> ring

section Words

variable (hn : ∀ i k j, i + j ≠ 1 → n (i + 4 * k + j) = ∑ a ∈ t, η a *
    (M 1 1 ^ i * (M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ k * M 1 1 ^ j) (left a) (right a))
include hn

private theorem exists_eq_mul : ∃ γ, ∀ m, n (m + 6) = γ * n (m + 2) := by
  have h0 : ∀ m, n (m + 2) = ∑ a ∈ t, η a * (M 1 1 ^ (m + 2)) (left a) (right a) := fun m => by
    simpa using hn (m + 2) 0 0 (by omega)
  refine ⟨∏ p with p 1 = p 0, M 1 1 p (nextSigns 1 1 p), fun m => ?_⟩
  rw [h0, h0, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [show m + 4 + 2 = m + 1 + 5 by ring, pow_add_five_eq_smul hM, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Four further insertions** multiply the numbers by a constant. -/
private theorem add_six_eq (m : ℕ) : n (m + 6) = turnedCycle M 1 * n (m + 2) := by
  obtain ⟨γ, h3⟩ := exists_eq_mul hM hn
  have h4 : ∀ k, 2 * n (m + 4 * k + 2) =
      (turnedCycle M 1 ^ k + turnedCycle M (-1) ^ k) * n (m + 2) := fun k => by
    have h0 := hn 0 0 (m + 2) (by omega)
    have h5 := hn 0 k (m + 2) (by omega)
    have h6 := hn 1 k (m + 1) (by omega)
    rw [mul_zero, add_zero, zero_add, pow_zero, pow_zero, one_mul, one_mul] at h0
    rw [pow_zero, one_mul, show 0 + 4 * k + (m + 2) = m + 4 * k + 2 by ring] at h5
    rw [pow_one, show 1 + 4 * k + (m + 1) = m + 4 * k + 2 by ring] at h6
    rw [two_mul]
    nth_rw 1 [h5]
    rw [h6, h0, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [pow_succ', turned_pow_mul_apply hM fun h => by
      rw [mul_apply_eq hM, apply_eq_zero hM h, zero_mul], mul_assoc (M 1 1), mul_apply_eq hM,
      mul_apply_eq hM]
    by_cases ha : left a 1 = left a 0
    · rw [turned_pow_mul_apply hM fun h => (h rfl).elim,
        show nextSigns 1 1 (left a) 0 = -left a 0 by simp [nextSigns]]
      rcases Int.units_eq_one_or (left a 0) with h | h <;> simp only [h, neg_neg] <;> ring
    · rw [apply_eq_zero hM ha]
      ring
  by_cases h5 : n (m + 2) = 0
  · rw [h3, h5, mul_zero, mul_zero]
  · have h6 : 2 * n (m + 6) = _ := h4 1
    have h7 : 2 * n (m + 4 + 6) = _ := h4 2
    rw [h3] at h6
    rw [h3, show m + 4 + 2 = m + 6 from rfl, h3] at h7
    have h8 : 2 * γ = turnedCycle M 1 + turnedCycle M (-1) :=
      mul_right_cancel₀ h5 (by linear_combination h6)
    have h9 : 2 * γ ^ 2 = turnedCycle M 1 ^ 2 + turnedCycle M (-1) ^ 2 :=
      mul_right_cancel₀ h5 (by linear_combination h7)
    have h10 : 2 * (turnedCycle M 1 - γ) ^ 2 = 0 := by
      linear_combination (2 * γ - turnedCycle M 1 + turnedCycle M (-1)) * h8 - h9
    rw [h3, sub_eq_zero.1 (show turnedCycle M 1 - γ = 0 by simpa using h10)]

variable (hM' : ∀ s, turnedCycle M s ≠ 0)
include hM'

/-- **Four further insertions** multiply the numbers by a constant.  If there is only one letter,
then the sign of the term changes, and the ends of the rest are different. -/
theorem eq_turnedCycle_mul {B : Type*} {t' : Finset B} {η' : B → ℤ}
    {left' right' : B → Fin 3 → ℤˣ} (hn' : ∀ k, n (1 + 4 * k) = ∑ b ∈ t', η' b *
      ((M 1 (-1) * M (-1) 1 * M 1 (-1) * M (-1) 1) ^ k * M 1 (-1)) (left' b) (right' b)) (m : ℕ) :
    n (m + 5) = turnedCycle M 1 * n (m + 1) := by
  cases m with
  | zero =>
    have h1 := turned_recurrence hM (fun b _ h => apply_eq_zero hM h _) hn'
    have h2 : n (1 + 8) = turnedCycle M 1 * n (1 + 4) := add_six_eq hM hn 3
    refine mul_left_cancel₀ (hM' (-1)) ?_
    rw [zero_add, zero_add, show 5 = 1 + 4 by rfl]
    linear_combination h2 - h1
  | succ m => exact add_six_eq hM hn m

/-- **Four insertions** do not make the number zero. -/
theorem four_ne_zero_of_zero_ne_zero (ht : ∀ a ∈ t, left a 1 = left a 0) (h0 : n 0 ≠ 0) :
    n 4 ≠ 0 := by
  intro h4
  obtain ⟨γ, hγ⟩ := exists_eq_mul hM hn
  have h1 := turned_recurrence (M' := 1) (m := 0) hM (fun a ha h => (h (ht a ha)).elim) fun k => by
    simpa using hn 0 k 0 (by simp)
  refine mul_ne_zero (mul_ne_zero (hM' 1) (hM' (-1))) h0 ?_
  simpa [h4, hγ 2] using h1

end Words

end FurtherProofs.PropertyP
