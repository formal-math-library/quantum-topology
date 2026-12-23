/-
Signs of solutions on spaces which are joined crosswise at necks of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NextSigns
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spaces which are joined crosswise

Solutions with one insertion lead from each critical point on the neck of genus two to the next one.
The matrix of their numbers is a constant times the cyclic permutation of the four critical points,
in suitable coordinates.  So the numbers for a space which is joined crosswise from two others are
those of the two spaces, summed over all distributions of the insertions.

## Main definition

* `FurtherProofs.PropertyP.signsPosition`: the position of a critical point on the cycle.

## Main results

* `FurtherProofs.PropertyP.exists_pow_apply_eq`: the powers of the matrix.
* `FurtherProofs.PropertyP.exists_joined_ne_zero`: the numbers for the joined space do not all
  vanish.
-/

open Finset

noncomputable section

namespace FurtherProofs.PropertyP

/-- The position of the critical point with the signs `p` on the cycle of `nextSigns 1 1`, if the
first two signs are equal. -/
def signsPosition (p : Fin 3 → ℤˣ) : ZMod 4 :=
  if p 0 = 1 then if p 2 = 1 then 0 else 2 else if p 2 = 1 then 3 else 1

theorem signsPosition_nextSigns (p : Fin 3 → ℤˣ) :
    signsPosition (nextSigns 1 1 p) = signsPosition p + 1 := by
  revert p
  decide

theorem eq_of_signsPosition_eq {p q : Fin 3 → ℤˣ} (hp : p 0 = p 1) (hq : q 0 = q 1)
    (h : signsPosition p = signsPosition q) : p = q := by
  revert p q
  decide

variable {M : Matrix (Fin 3 → ℤˣ) (Fin 3 → ℤˣ) ℤ}
  (hM : ∀ p q, M p q ≠ 0 → p 1 = p 0 ∧ q = nextSigns 1 1 p)

/-- **Coordinates** in which the entries of the matrix on the cycle are equal. -/
theorem exists_eq_mul_div (h0 : ∀ p, p 0 = p 1 → M p (nextSigns 1 1 p) ≠ 0) :
    ∃ (w : ℂ) (u : (Fin 3 → ℤˣ) → ℂ), w ≠ 0 ∧ (∀ p, u p ≠ 0) ∧
      ∀ p, p 0 = p 1 → (M p (nextSigns 1 1 p) : ℂ) = w * u p / u (nextSigns 1 1 p) := by
  let μ (p : Fin 3 → ℤˣ) : ℂ := M p (nextSigns 1 1 p)
  have hμ : ∀ p, p 0 = p 1 → μ p ≠ 0 := fun p hp => Int.cast_ne_zero.2 (h0 p hp)
  have h1 := hμ ![1, 1, 1] rfl
  have h2 := hμ ![-1, -1, -1] rfl
  have h3 := hμ ![1, 1, -1] rfl
  have h4 := hμ ![-1, -1, 1] rfl
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (μ ![1, 1, 1] * μ ![-1, -1, -1] * μ ![1, 1, -1] * μ ![-1, -1, 1]) (n := 4) (by norm_num)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hw
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4 hw.symm
  let u (p : Fin 3 → ℤˣ) : ℂ := if p 0 = 1 then if p 2 = 1 then 1 else
    w ^ 2 / (μ ![1, 1, 1] * μ ![-1, -1, -1]) else if p 2 = 1 then
      w ^ 3 / (μ ![1, 1, 1] * μ ![-1, -1, -1] * μ ![1, 1, -1]) else w / μ ![1, 1, 1]
  refine ⟨w, u, hw0, fun p => ?_, fun p hp => ?_⟩
  · simp only [u]
    split_ifs <;> simp [h1, h2, h3, hw0]
  · have h5 : p = ![p 0, p 0, p 2] := by
      ext i
      fin_cases i
      exacts [rfl, congrArg Units.val hp.symm, rfl]
    have h6 : ∀ s r : ℤˣ, nextSigns 1 1 ![s, s, r] = ![-s, -s, -(s * r)] := by decide
    have h7 : (-1 : ℤˣ) ≠ 1 := by decide
    change μ p = _
    rw [h5, h6]
    rcases Int.units_eq_one_or (p 0) with h8 | h8 <;>
      rcases Int.units_eq_one_or (p 2) with h9 | h9 <;> rw [h8, h9] <;> simp [u, h7] <;>
        field_simp
    linear_combination -hw

include hM

/-- Four steps are zero if one of the entries on the cycle is zero. -/
private theorem pow_add_four_eq_zero {p : Fin 3 → ℤˣ} (hp : p 0 = p 1)
    (h : M p (nextSigns 1 1 p) = 0) (m : ℕ) : M ^ (m + 4) = 0 := by
  have h1 : ∀ (m : ℕ) r q, (M ^ (m + 1)) r q =
      M r (nextSigns 1 1 r) * (M ^ m) (nextSigns 1 1 r) q := fun m r q => by
    rw [pow_succ', Matrix.mul_apply, sum_eq_single (nextSigns 1 1 r) (fun s _ hs => by
      rw [not_ne_iff.1 fun h => hs (hM r s h).2, zero_mul]) (by simp)]
  have h2 : ∀ p r : Fin 3 → ℤˣ, p 0 = p 1 → r 1 = r 0 → r = p ∨ nextSigns 1 1 r = p ∨
      nextSigns 1 1 (nextSigns 1 1 r) = p ∨
        nextSigns 1 1 (nextSigns 1 1 (nextSigns 1 1 r)) = p := by decide
  ext r q
  rw [h1, h1, h1, h1, Matrix.zero_apply]
  by_cases hr : r 1 = r 0
  · rcases h2 p r hp hr with h3 | h3 | h3 | h3 <;> simp [h3, h]
  · rw [not_ne_iff.1 fun h => hr (hM r _ h).1, zero_mul]

/-- **The powers of the matrix** in other coordinates. -/
theorem exists_pow_apply_eq (h0 : ∀ p, p 0 = p 1 → M p (nextSigns 1 1 p) ≠ 0) :
    ∃ (w : ℂ) (u : (Fin 3 → ℤˣ) → ℂ), w ≠ 0 ∧ (∀ p, u p ≠ 0) ∧ ∀ m p q,
      ((M ^ (m + 1)) p q : ℂ) = if p 0 = p 1 ∧ q 0 = q 1 ∧
        signsPosition q = signsPosition p + (m + 1 : ℕ) then w ^ (m + 1) * u p / u q else 0 := by
  obtain ⟨w, u, hw, hu, h⟩ := exists_eq_mul_div h0
  have h1 : ∀ p, p 0 = p 1 → nextSigns 1 1 p 0 = nextSigns 1 1 p 1 := fun _ _ => rfl
  have h2 : ∀ p q, p 0 ≠ p 1 → M p q = 0 := fun p q hp =>
    not_ne_iff.1 fun h => hp (hM p q h).1.symm
  refine ⟨w, u, hw, hu, fun m => ?_⟩
  induction m with
  | zero =>
    intro p q
    rw [zero_add, pow_one, pow_one]
    by_cases hp : p 0 = p 1
    · by_cases hq : q = nextSigns 1 1 p
      · rw [hq, h p hp, if_pos ⟨hp, h1 p hp, by rw [signsPosition_nextSigns, Nat.cast_one]⟩]
      · rw [not_ne_iff.1 fun h => hq (hM p q h).2, Int.cast_zero, if_neg]
        rintro ⟨-, h3, h4⟩
        refine hq (eq_of_signsPosition_eq h3 (h1 p hp) ?_)
        rw [h4, signsPosition_nextSigns, Nat.cast_one]
    · rw [h2 p q hp, Int.cast_zero, if_neg fun h => hp h.1]
  | succ m ih =>
    intro p q
    rw [pow_succ', Matrix.mul_apply]
    by_cases hp : p 0 = p 1
    · rw [sum_eq_single (nextSigns 1 1 p) (fun r _ hr => by
        rw [not_ne_iff.1 fun h => hr (hM p r h).2, zero_mul]) (by simp), Int.cast_mul, ih, h p hp]
      have h3 : signsPosition (nextSigns 1 1 p) + (m + 1 : ℕ) =
          signsPosition p + (m + 1 + 1 : ℕ) := by
        rw [signsPosition_nextSigns, add_assoc, Nat.cast_succ (m + 1), add_comm 1]
      simp only [h3, h1 p hp, hp, true_and]
      split_ifs
      · have := hu (nextSigns 1 1 p)
        field_simp
        ring
      · rw [mul_zero]
    · rw [sum_eq_zero fun r _ => by rw [h2 p r hp, zero_mul], Int.cast_zero, if_neg fun h => hp h.1]

/-- **Two spaces are joined crosswise** at necks of genus two.  If the numbers for both spaces are
not zero, then some number for the new space is not zero. -/
theorem exists_joined_ne_zero {A : Bool → Type*} {t : ∀ i, Finset (A i)} {η : ∀ i, A i → ℤ}
    {left right : ∀ i, A i → Fin 3 → ℤˣ} {n : Bool → ℕ → ℤ}
    (hn : ∀ i m, n i m = ∑ a ∈ t i, η i a * (M ^ m) (left i a) (right i a)) {m : Bool → ℕ}
    (hm : ∀ i, n i (m i + 5) ≠ 0) (hmn : ∀ i k, n i (k + 1) ≠ 0 → k + 1 ≡ m i + 1 [MOD 4])
    {n' : ℕ → ℕ → ℤ} {ζ : A false → A true → ℤ} {χ : ℤ} (hχ : χ ≠ 0)
    (hζ : ∀ a ∈ t false, ∀ b ∈ t true, left _ a 0 = left _ a 1 → right _ a 0 = right _ a 1 →
      left _ b 0 = left _ b 1 → right _ b 0 = right _ b 1 → ζ a b = χ * (η _ a * η _ b))
    (hn' : ∀ k k', n' k k' = ∑ a ∈ t false, ∑ b ∈ t true,
      ζ a b * ((M ^ k) (left _ a) (right _ b) * (M ^ k') (left _ b) (right _ a))) :
    ∃ k k', n' (k + 1) (k' + 1) ≠ 0 := by
  have h0 : ∀ p, p 0 = p 1 → M p (nextSigns 1 1 p) ≠ 0 := fun p hp h => hm false (by
    rw [hn, pow_add_four_eq_zero hM hp h (m false + 1)]
    exact sum_eq_zero fun a _ => mul_zero _)
  obtain ⟨w, u, hw, hu, h1⟩ := exists_pow_apply_eq hM h0
  let P i (a : A i) := signsPosition (left i a)
  let Q i (a : A i) := signsPosition (right i a)
  let c i (a : A i) : ℂ := if left i a 0 = left i a 1 ∧ right i a 0 = right i a 1 then
    η i a * (u (left i a) / u (right i a)) else 0
  let F i (r : ZMod 4) : ℂ := ∑ a ∈ t i, if Q i a = P i a + r then c i a else 0
  let G (r r' : ZMod 4) : ℂ := ∑ a ∈ t false, ∑ b ∈ t true,
    if Q _ b = P _ a + r ∧ Q _ a = P _ b + r' then c _ a * c _ b else 0
  have h2 : ∀ i k, (n i (k + 1) : ℂ) = w ^ (k + 1) * F i (k + 1 : ℕ) := fun i k => by
    rw [hn, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Int.cast_mul, h1]
    simp only [c, P, Q]
    split_ifs <;> first | tauto | ring
  have h3 : ∀ k k', (n' (k + 1) (k' + 1) : ℂ) =
      χ * w ^ (k + 1) * w ^ (k' + 1) * G (k + 1 : ℕ) (k' + 1 : ℕ) := fun k k' => by
    rw [hn', Int.cast_sum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [Int.cast_sum, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [Int.cast_mul, Int.cast_mul, h1, h1]
    by_cases h4 : (left _ a 0 = left _ a 1 ∧ right _ a 0 = right _ a 1) ∧
        left _ b 0 = left _ b 1 ∧ right _ b 0 = right _ b 1
    · obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h4
      rw [hζ a ha b hb h4 h5 h6 h7]
      simp only [c, P, Q, h4, h5, h6, h7, true_and, and_self, if_true]
      by_cases h8 : signsPosition (right _ b) = signsPosition (left _ a) + (k + 1 : ℕ) <;>
        by_cases h9 : signsPosition (right _ a) = signsPosition (left _ b) + (k' + 1 : ℕ) <;>
        simp only [h8, h9, and_self, and_true, and_false, if_true, if_false, mul_zero, zero_mul]
      push_cast
      ring
    · have h5 : c _ a * c _ b = 0 := by
        rw [not_and_or] at h4
        exact mul_eq_zero.2 (h4.imp (fun h => if_neg h) fun h => if_neg h)
      rw [h5, ite_self, mul_zero, ite_zero_mul_ite_zero,
        if_neg fun h => h4 ⟨⟨h.1.1, h.2.2.1⟩, h.2.1, h.1.2.1⟩, mul_zero]
  have h4 : ∀ s, ∑ r, G r (s - r) = ∑ r, F false r * F true (s - r) := fun s => by
    simp only [G, F, sum_mul_sum]
    rw [sum_comm, sum_comm (s := univ) (t := t false)]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_comm (s := univ) (t := t true)]
    refine sum_congr rfl fun b _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (Q _ a - Q _ b)) _ _ fun r => ?_
    have h5 : Q _ b = P _ a + r ∧ Q _ a = P _ b + (s - r) ↔
        Q _ a = P _ a + (r + (Q _ a - Q _ b)) ∧ Q _ b = P _ b + (s - (r + (Q _ a - Q _ b))) :=
      and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
    exact (if_congr h5 rfl rfl).trans (ite_zero_mul_ite_zero ..).symm
  have h5 : ∀ r : ZMod 4, ∃ k : ℕ, ((k + 1 : ℕ) : ZMod 4) = r := fun r => ⟨r.val + 3, by
    rw [add_assoc, Nat.cast_add, ZMod.natCast_zmod_val]
    exact add_zero r⟩
  have h6 : ∀ i r, F i r ≠ 0 → r = (m i + 1 : ℕ) := fun i r hr => by
    obtain ⟨k, rfl⟩ := h5 r
    refine (ZMod.natCast_eq_natCast_iff _ _ _).2 (hmn i k fun h => ?_)
    have h6 := h2 i k
    rw [h, Int.cast_zero, zero_eq_mul] at h6
    exact h6.elim (pow_ne_zero _ hw) hr
  have h7 : ∀ i, F i (m i + 1 : ℕ) ≠ 0 := fun i h => hm i (by
    have h7 := h2 i (m i + 4)
    rw [show ((m i + 4 + 1 : ℕ) : ZMod 4) = (m i + 1 : ℕ) by
      rw [add_right_comm, Nat.cast_add (m i + 1) 4]
      exact add_zero _, h, mul_zero] at h7
    exact_mod_cast h7)
  by_contra! h
  have h8 := h4 ((m false + 1 : ℕ) + (m true + 1 : ℕ))
  rw [sum_eq_zero fun r _ => ?_, sum_eq_single ((m false + 1 : ℕ) : ZMod 4) (fun r _ hr => ?_)
    (by simp), add_sub_cancel_left] at h8
  · exact mul_ne_zero (h7 false) (h7 true) h8.symm
  · rw [not_ne_iff.1 fun h => hr (h6 _ _ h), zero_mul]
  · obtain ⟨k, hk⟩ := h5 r
    obtain ⟨k', hk'⟩ := h5 ((m false + 1 : ℕ) + (m true + 1 : ℕ) - r)
    have h8 := h3 k k'
    rw [h, Int.cast_zero, zero_eq_mul, hk, hk'] at h8
    exact h8.resolve_left (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hχ) (pow_ne_zero _ hw))
      (pow_ne_zero _ hw))

end FurtherProofs.PropertyP
