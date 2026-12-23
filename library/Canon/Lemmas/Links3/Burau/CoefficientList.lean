import Canon.Lemmas.Burau.ListDeterminant
import Canon.Lemmas.Burau.StateSum

/-!
# The Alexander polynomial of a braid word from coefficient lists

The determinant of `ρ̄(β) - 1` of a braid word, times a power of `t`, is computed on coefficient
lists (`Burau.polyDet`).  Here the quotient by `1 + t + ⋯ + t ^ (m - 1)` is compared with a given
list, which gives the normalised Alexander polynomial of the closure of the word.

* `Published3.alexander_mk_eq`: the Alexander polynomial of a braid word.
-/

namespace Published3

open LaurentPolynomial Finset Burau

/-- The value of a list with equal entries. -/
theorem polyAt_replicate {R : Type*} [CommRing R] (x : R) (m : ℕ) (s : ℤ) :
    polyAt x (List.replicate m s) = s * ∑ j ∈ range m, x ^ j := by
  induction m with
  | zero => simp [polyAt]
  | succ m ih =>
    rw [List.replicate_succ, polyAt, ih, geom_sum_succ]
    ring

/-- The **Alexander polynomial of a braid word** on `m` strands, checked on coefficient lists:
if `t ^ (c (m - 1))` times the determinant of `1 - ρ̄(β)`, for a word with `c` negative letters, is
`t ^ a (1 + t + ⋯ + t ^ (m - 1))` times the polynomial with the coefficients `Δ`, then the
normalised Alexander polynomial is that polynomial times a power of `t`. -/
theorem alexander_mk_eq {m : ℕ} (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) (a : ℕ)
    (Δ : List ℤ) (k : ℤ)
    (h : polyEqv (polyDet (m - 1) (subOneEntry (m - 1) (w.map fun l => (l.1.val, l.2))))
      (List.replicate a 0 ++ polyMul (List.replicate m ((-1) ^ (m - 1))) Δ) = true)
    (hk : ((m - 1 : ℕ) - ColoredJones.wordExponent w) / 2 + a -
      (w.countP (fun l => !l.2) * (m - 1) : ℕ) = k) :
    alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) = T k * polyAt (T 1) Δ := by
  set β := Braid.BraidGroup.mk m (FreeGroup.mk w)
  have hpow := congrArg Matrix.det (pow_smul_sub_one_eq_of (T 1 : ℤ[T;T⁻¹]) (reducedBurau m)
    (fun i => reducedBurau_σ_val i) w)
  have happ : ∀ (p : List ℤ) (b : ℕ), polyAt (T 1 : ℤ[T;T⁻¹]) (List.replicate b 0 ++ p) =
      T 1 ^ b * polyAt (T 1) p := fun p b => by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [List.replicate_succ, List.cons_append, polyAt, ih, Int.cast_zero]
      ring
  rw [Matrix.det_smul, Fintype.card_fin, det_of_polyAt, polyAt_eq_of_polyEqv _ _ _ h, happ,
    polyAt_polyMul, polyAt_replicate, ← sum_range_T_mul_alex hm β] at hpow
  have hsum : (∑ j ∈ range m, (T 1 : ℤ[T;T⁻¹]) ^ j) = ∑ j ∈ range m, T (j : ℤ) := by
    simp [T_pow]
  rw [hsum] at hpow
  have hs : ((-1 : ℤ[T;T⁻¹]) ^ (m - 1)) * (-1) ^ (m - 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have key : ((T 1 : ℤ[T;T⁻¹]) ^ w.countP (fun l => !l.2)) ^ (m - 1) * alex tUnit 1 β =
      (T 1) ^ a * polyAt (T 1) Δ := by
    refine mul_left_cancel₀ (sum_range_T_ne_zero hm) ?_
    push_cast at hpow
    linear_combination (-1) ^ (m - 1) * hpow -
      (((T 1 : ℤ[T;T⁻¹]) ^ w.countP (fun l => !l.2)) ^ (m - 1) *
        (∑ j ∈ range m, T (j : ℤ)) * alex tUnit 1 β -
        (T 1) ^ a * (∑ j ∈ range m, T (j : ℤ)) * polyAt (T 1) Δ) * hs
  rw [alexander_eq, toAdd_exponentSum_mk_eq_wordExponent, ← hk, T_sub, T_add, mul_assoc, mul_assoc]
  have hc : (T (-((w.countP (fun l => !l.2) * (m - 1) : ℕ) : ℤ)) : ℤ[T;T⁻¹]) *
      ((T 1) ^ w.countP (fun l => !l.2)) ^ (m - 1) = 1 := by
    rw [← pow_mul, T_pow, mul_one, ← T_add, neg_add_cancel, T_zero]
  have ha : (T 1 : ℤ[T;T⁻¹]) ^ a = T (a : ℤ) := by rw [T_pow, mul_one]
  rw [ha] at key
  linear_combination T (((m - 1 : ℕ) - ColoredJones.wordExponent w) / 2) *
    (T (-((w.countP (fun l => !l.2) * (m - 1) : ℕ) : ℤ)) * key - alex tUnit 1 β * hc)

/-- A power of `t` times the value of a coefficient list, one coefficient after the other. -/
theorem T_mul_polyAt_cons (k a : ℤ) (p : List ℤ) :
    T k * polyAt (T 1) (a :: p) = ((a : ℤ[T;T⁻¹]) * T k + T (k + 1) * polyAt (T 1) p) := by
  rw [polyAt, T_add]
  ring

end Published3
