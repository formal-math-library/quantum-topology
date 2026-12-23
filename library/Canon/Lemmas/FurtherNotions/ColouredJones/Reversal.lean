/-
The coloured Jones polynomials of a braid word read backwards and of its mirror image.
-/
import Canon.ColoredJones.KnotFunction
import Canon.Lemmas.ColoredJones.BraidingInverse
import Canon.Lemmas.ColoredJones.Mirror

/-!
# The coloured Jones polynomials of a reversed braid word and of its mirror image

The closure of a braid word that is read backwards is the closure of the word with its
orientation reversed.  This file shows that the coloured Jones polynomial does not change.  For
the word in which the generators and their inverses are exchanged, whose closure is the mirror
image, `T` and `T⁻¹` are exchanged.

The two matrices of the state sum are symmetric for a weighted scalar product: with the weight
`[n choose x] T ^ (2 x²)` of the label `x`, the entry in row `(c, d)` and column `(a, b)`, times
the weights of `c` and `d`, is the entry in row `(a, b)` and column `(c, d)`, times the weights of
`a` and `b`.  Hence the matrix of the reversed word is the transpose of the matrix of the word up
to the weights, and the two have the same diagonal entries.

## Main results

* `FurtherNotions.ColouredJones.braidMatrix_reverse_apply_self`: the diagonal entries of the matrix of
  the reversed word.
* `FurtherNotions.ColouredJones.framed_reverse`, `FurtherNotions.ColouredJones.framed_mirror`: the framed
  coloured Jones polynomials of the reversed word and of the mirror image.
-/

open LaurentPolynomial QuantumGroup ColoredJones

noncomputable section

namespace FurtherNotions.ColouredJones

/-- The weight `[n choose x] T ^ (2 x²)` of the label `x`. -/
def labelWeight (n x : ℕ) : ℤ[T;T⁻¹] := qBinomial v n x * T (2 * (x : ℤ) ^ 2)

/-- Trinomial revision: `[x + k choose k] [n choose x + k] = [n choose x] [n - x choose k]`. -/
theorem qBinomial_mul_qBinomial_sub {n x k : ℕ} (h : x + k ≤ n) :
    qBinomial v (x + k) k * qBinomial v n (x + k) = qBinomial v n x * qBinomial v (n - x) k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := qBinomial_mul_qBinomial_add x k j
  have h2 := qBinomial_symm v (show x + k ≤ x + k + j by omega)
  have h3 := qBinomial_symm v (show x ≤ x + k + j by omega)
  rw [show x + k + j - (x + k) = j by omega] at h2
  rw [show x + k + j - x = k + j by omega] at h3 ⊢
  rwa [h2, show x + (k + j) = x + k + j by omega, h3] at h1

/-- The matrix of the braiding is symmetric up to the weights of the labels. -/
theorem bPlus_mul_labelWeight {n a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hd : d ≤ n) :
    bPlus (n + 1) (n + 1) a b c d * (labelWeight n c * labelWeight n d) =
      bPlus (n + 1) (n + 1) c d a b * (labelWeight n a * labelWeight n b) := by
  unfold bPlus
  by_cases h : b ≤ c ∧ c + d = a + b
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain rfl : a = d + k := by omega
    rw [if_pos ⟨h1, h2⟩, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
    unfold fPlus labelWeight
    have e1 : (((n + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((d + k : ℕ) : ℤ)) = ((n - d : ℕ) : ℤ) := by
      omega
    have e2 : (((n + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((b + k : ℕ) : ℤ)) = ((n - b : ℕ) : ℤ) := by
      omega
    rw [e1, e2, braceFactorial_natCast, braceFactorial_natCast]
    have hb' := qBinomial_mul_qBinomial_sub (show b + k ≤ n from hc)
    have hd' := qBinomial_mul_qBinomial_sub (show d + k ≤ n from ha)
    have hT : (T (-(((((n + 1 : ℕ) : ℤ) - 1 - 2 * ((d + k : ℕ) : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ))) + (k : ℤ) * ((k : ℤ) - 1))) : ℤ[T;T⁻¹]) *
          (T (2 * ((b + k : ℕ) : ℤ) ^ 2) * T (2 * (d : ℤ) ^ 2)) =
        T (-(((((n + 1 : ℕ) : ℤ) - 1 - 2 * ((b + k : ℕ) : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * (d : ℤ))) + (k : ℤ) * ((k : ℤ) - 1))) *
          (T (2 * ((d + k : ℕ) : ℤ) ^ 2) * T (2 * (b : ℤ) ^ 2)) := by
      rw [← T_add, ← T_add, ← T_add, ← T_add]
      congr 1
      push_cast
      ring
    generalize (T (-(((((n + 1 : ℕ) : ℤ) - 1 - 2 * ((d + k : ℕ) : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * (b : ℤ))) + (k : ℤ) * ((k : ℤ) - 1))) : ℤ[T;T⁻¹]) = t₁
      at hT ⊢
    generalize (T (-(((((n + 1 : ℕ) : ℤ) - 1 - 2 * ((b + k : ℕ) : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * (d : ℤ))) + (k : ℤ) * ((k : ℤ) - 1))) : ℤ[T;T⁻¹]) = t₂
      at hT ⊢
    linear_combination ((-1) ^ k * (T 2 - T (-2)) ^ k * qFactorial v k) *
      (qBinomial v (b + k) k * qBinomial v n (b + k) * (qBinomial v n d * qBinomial v (n - d) k) *
          hT +
        t₂ * (T (2 * ((d + k : ℕ) : ℤ) ^ 2) * T (2 * (b : ℤ) ^ 2)) *
          ((qBinomial v n d * qBinomial v (n - d) k) * hb' -
            (qBinomial v n b * qBinomial v (n - b) k) * hd'))
  · rw [if_neg h, if_neg (by omega), zero_mul, zero_mul]

/-- The matrix of the inverse braiding is symmetric up to the weights of the labels. -/
theorem bMinus_mul_labelWeight {n a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hd : d ≤ n) :
    bMinus (n + 1) (n + 1) a b c d * (labelWeight n c * labelWeight n d) =
      bMinus (n + 1) (n + 1) c d a b * (labelWeight n a * labelWeight n b) := by
  unfold bMinus
  by_cases h : c ≤ b ∧ c + d = a + b
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain rfl : d = a + k := by omega
    rw [if_pos ⟨h1, h2⟩, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
    unfold fMinus labelWeight
    have e1 : (((n + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((c + k : ℕ) : ℤ)) = ((n - c : ℕ) : ℤ) := by
      omega
    have e2 : (((n + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((a + k : ℕ) : ℤ)) = ((n - a : ℕ) : ℤ) := by
      omega
    rw [e1, e2, braceFactorial_natCast, braceFactorial_natCast]
    have ha' := qBinomial_mul_qBinomial_sub (show a + k ≤ n from hd)
    have hc' := qBinomial_mul_qBinomial_sub (show c + k ≤ n from hb)
    have hT : (T (((((n + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ) - 2 * (k : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((c + k : ℕ) : ℤ) + 2 * (k : ℤ))) +
            (k : ℤ) * ((k : ℤ) - 1)) : ℤ[T;T⁻¹]) *
          (T (2 * (c : ℤ) ^ 2) * T (2 * ((a + k : ℕ) : ℤ) ^ 2)) =
        T (((((n + 1 : ℕ) : ℤ) - 1 - 2 * (c : ℤ) - 2 * (k : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a + k : ℕ) : ℤ) + 2 * (k : ℤ))) +
            (k : ℤ) * ((k : ℤ) - 1)) *
          (T (2 * (a : ℤ) ^ 2) * T (2 * ((c + k : ℕ) : ℤ) ^ 2)) := by
      rw [← T_add, ← T_add, ← T_add, ← T_add]
      congr 1
      push_cast
      ring
    generalize (T (((((n + 1 : ℕ) : ℤ) - 1 - 2 * (a : ℤ) - 2 * (k : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((c + k : ℕ) : ℤ) + 2 * (k : ℤ))) +
            (k : ℤ) * ((k : ℤ) - 1)) : ℤ[T;T⁻¹]) = t₁ at hT ⊢
    generalize (T (((((n + 1 : ℕ) : ℤ) - 1 - 2 * (c : ℤ) - 2 * (k : ℤ)) *
          (((n + 1 : ℕ) : ℤ) - 1 - 2 * ((a + k : ℕ) : ℤ) + 2 * (k : ℤ))) +
            (k : ℤ) * ((k : ℤ) - 1)) : ℤ[T;T⁻¹]) = t₂ at hT ⊢
    linear_combination ((T 2 - T (-2)) ^ k * qFactorial v k) *
      (qBinomial v (a + k) k * qBinomial v n (a + k) * (qBinomial v n c * qBinomial v (n - c) k) *
          hT +
        t₂ * (T (2 * (a : ℤ) ^ 2) * T (2 * ((c + k : ℕ) : ℤ) ^ 2)) *
          ((qBinomial v n c * qBinomial v (n - c) k) * ha' -
            (qBinomial v n a * qBinomial v (n - a) k) * hc'))
  · rw [if_neg h, if_neg (by omega), zero_mul, zero_mul]

/-- The weight of a labelling of the strands: the product of the weights of its labels. -/
def labellingWeight {n m : ℕ} (a : Fin m → Fin (n + 1)) : ℤ[T;T⁻¹] :=
  ∏ j, labelWeight n (a j)

/-- The matrix of a letter is symmetric up to the weights of the labellings. -/
theorem letterMatrix_mul_labellingWeight (n m : ℕ) (x : Fin (m - 1) × Bool)
    (b a : Fin m → Fin (n + 1)) :
    YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m x b a * labellingWeight b =
      YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m x a b * labellingWeight a := by
  obtain ⟨i, s⟩ := x
  unfold YangBaxter.letterMatrix
  dsimp only
  by_cases h : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = a j
  · rw [if_pos h, if_pos fun j h1 h2 => (h j h1 h2).symm]
    have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := fun hh => by
      have := congrArg Fin.val hh
      simp at this
    have hw : ∀ c : Fin m → Fin (n + 1), labellingWeight c =
        labelWeight n (c ⟨i.val, by omega⟩) * labelWeight n (c ⟨i.val + 1, by omega⟩) *
          ∏ j ∈ Finset.univ \ {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}, labelWeight n (c j) := by
      intro c
      unfold labellingWeight
      rw [← Finset.prod_pair (f := fun j => labelWeight n (c j)) hne, mul_comm,
        Finset.prod_sdiff (Finset.subset_univ _)]
    have hr : ∏ j ∈ Finset.univ \ {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩},
          labelWeight n (b j) =
        ∏ j ∈ Finset.univ \ {⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩}, labelWeight n (a j) :=
      Finset.prod_congr rfl fun j hj => by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [h j (fun hh => hj.2.1 (Fin.ext hh)) fun hh => hj.2.2 (Fin.ext hh)]
    rw [hw b, hw a, hr]
    refine (mul_assoc _ _ _).symm.trans (Eq.trans (congrArg (· * _) ?_) (mul_assoc _ _ _))
    cases s
    · exact bMinus_mul_labelWeight (a ⟨i.val, by omega⟩).is_le (a ⟨i.val + 1, by omega⟩).is_le
        (b ⟨i.val, by omega⟩).is_le (b ⟨i.val + 1, by omega⟩).is_le
    · exact bPlus_mul_labelWeight (a ⟨i.val, by omega⟩).is_le (a ⟨i.val + 1, by omega⟩).is_le
        (b ⟨i.val, by omega⟩).is_le (b ⟨i.val + 1, by omega⟩).is_le
  · rw [if_neg h, if_neg fun hh => h fun j h1 h2 => (hh j h1 h2).symm, zero_mul, zero_mul]

/-- The matrix of the reversed word is the transpose of the matrix of the word, up to the weights
of the labellings. -/
theorem braidMatrix_reverse_mul_labellingWeight (n m : ℕ) (w : List (Fin (m - 1) × Bool))
    (b a : Fin m → Fin (n + 1)) :
    braidMatrix (n + 1) m w.reverse b a * labellingWeight b =
      braidMatrix (n + 1) m w a b * labellingWeight a := by
  unfold braidMatrix
  induction w generalizing b a with
  | nil =>
    rw [List.reverse_nil, YangBaxter.wordMatrix_nil]
    by_cases h : b = a
    · rw [h]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun hh => h hh.symm, zero_mul, zero_mul]
  | cons x w ih =>
    rw [List.reverse_cons, YangBaxter.wordMatrix_append, YangBaxter.wordMatrix_cons,
      YangBaxter.wordMatrix_cons, YangBaxter.wordMatrix_nil, mul_one, Matrix.mul_apply,
      Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    linear_combination YangBaxter.letterMatrix (rPlus (n + 1)) (rMinus (n + 1)) m x c a * ih b c +
      YangBaxter.wordMatrix (rPlus (n + 1)) (rMinus (n + 1)) m w c b *
        letterMatrix_mul_labellingWeight n m x c a

/-- The weight of a labelling is not zero. -/
theorem labellingWeight_ne_zero {n m : ℕ} (a : Fin m → Fin (n + 1)) : labellingWeight a ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (fun h => ?_) (isUnit_T _).ne_zero
  have h1 := qBinomial_mul_qFactorial v (show ((a j : Fin (n + 1)) : ℕ) ≤ n from Fin.is_le _)
  rw [h, zero_mul] at h1
  exact qFactorial_v_ne_zero n h1.symm

/-- The matrix of the reversed word has the diagonal entries of the matrix of the word. -/
theorem braidMatrix_reverse_apply_self (n m : ℕ) (w : List (Fin (m - 1) × Bool))
    (a : Fin m → Fin (n + 1)) :
    braidMatrix (n + 1) m w.reverse a a = braidMatrix (n + 1) m w a a :=
  mul_right_cancel₀ (labellingWeight_ne_zero a) (braidMatrix_reverse_mul_labellingWeight n m w a a)

/-- **Reversal**: a braid word read backwards has the framed coloured Jones polynomial of the
word. -/
theorem framed_reverse (n m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    framed (n + 1) m w.reverse = framed (n + 1) m w :=
  Finset.sum_congr rfl fun a _ => by rw [braidMatrix_reverse_apply_self]

/-- The framed coloured Jones polynomial of the mirror image of a word. -/
theorem framed_mirror (N m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)) :
    framed N (m + 1) (w.map fun x => (x.1, !x.2)) = invert (framed N (m + 1) w) := by
  have h := unnormalized_mirror N m w
  rw [unnormalized, unnormalized, wordExponent_map_not, map_mul, invert_T, mul_neg] at h
  exact (isUnit_T _).mul_left_cancel h

/-- The powers of a power of the variable as a unit. -/
theorem val_zpow_eq_T {u : ℤ[T;T⁻¹]ˣ} {k : ℤ} (hu : (u : ℤ[T;T⁻¹]) = T k) (z : ℤ) :
    ((u ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (z * k) := by
  rw [show u = (AddMonoidAlgebra.of ℤ ℤ).toHomUnits (Multiplicative.ofAdd k) from Units.ext hu,
    ← map_zpow, ← ofAdd_zsmul]
  rfl

/-- The coloured Jones function of a word takes the values of the coloured Jones polynomials of its
mirror image. -/
theorem wordFunction_natCast_add_one (m : ℕ) (w : List (Fin (m - 1) × Bool)) (n : ℕ) :
    wordFunction ℤ m w ((n : ℤ) + 1) = invert (unnormalized (n + 1) m w) := by
  have h1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have h2 : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [wordFunction, h1, h2, one_smul]
  induction unnormalized (n + 1) m w using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T k a =>
    rw [eval₂_C_mul_T, val_zpow_eq_T (IsUnit.unit_spec _), mul_neg_one, map_mul, invert_C, invert_T]
    rfl

end FurtherNotions.ColouredJones
