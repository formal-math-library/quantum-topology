import Canon.Lemmas.JonesCounting.AltWord
import Canon.Lemmas.JonesDichotomy.NormalForm
import Canon.Lemmas.JonesDichotomy.Proj
import Canon.Lemmas.JonesDichotomy.TwistPolynomial

/-!
# The polynomial of a braid word for the alternating word

In the alternating word `JonesCounting.altWord (j + 1) w` every letter of `w` whose sign is not
the one of the parity of its index is replaced by `4 j + 3` letters of the other sign. In the
normal form of the generic path model at `z`, with the idempotent `p = e_i / δ` and `q = 1 - p`,
the `m`-th power of a positive letter is `q + (-z²) ^ m p` and that of a negative letter is
`p + (-z²) ^ m q`. So the normal form of the alternating word is the value at `T = (z⁸) ^ j` of
a matrix of polynomials in `T`, the product of `p - z⁶ T q` for the positive letters of the
wrong sign, `q - z⁶ T p` for the negative ones, and the constant normal forms of the other
letters. Its entries have degree at most the number of letters of the wrong sign, and its value
at `T = z⁻⁸` is the normal form of `w` itself times `-z⁻²` for each letter of the wrong sign.

## Main definitions

* `JonesRep.Generic.wrongCount`: the number of letters of the wrong sign.
* `JonesRep.Generic.altLetterPoly`, `JonesRep.Generic.altPoly`: the matrix of polynomials of a
  letter and of a word.

## Main statements

* `JonesRep.Generic.normWordMatrix_altWord`: the normal form of the alternating word is the
  value of the polynomial of the word at `(z⁸) ^ j`.
* `JonesRep.Generic.altPoly_map_eval_inv`: the value of the polynomial at `z⁻⁸`.
* `JonesRep.Generic.natDegree_altPoly_le`: the degree of its entries.
-/

namespace JonesRep.Generic

open Matrix JonesApproximation JonesCounting JonesDichotomy Polynomial

variable {K : Type*} [Field K]

/-! ### Powers of the normal forms of the letters -/

/-- The normal form of a product of two words is the product of their normal forms. -/
theorem normWordMatrix_append (z : K) (r n ℓ : ℕ) (w w' : List (Fin (n - 1) × Bool)) :
    normWordMatrix z r n ℓ (w ++ w') = normWordMatrix z r n ℓ w * normWordMatrix z r n ℓ w' := by
  unfold normWordMatrix
  rw [List.map_append, List.prod_append]

/-- The normal form of a word that repeats one letter is a power of the normal form of the
letter. -/
theorem normWordMatrix_replicate (z : K) (r n ℓ : ℕ) (k : ℕ) (x : Fin (n - 1) × Bool) :
    normWordMatrix z r n ℓ (List.replicate k x) = normLetter z r n ℓ x ^ k := by
  unfold normWordMatrix
  rw [List.map_replicate, List.prod_replicate]

/-- The loop value does not vanish when the weights of the vertices do not and there is a
generator. -/
theorem loop_ne_zero_of_weight {δ : K} {r n : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (i : Fin (n - 1)) : δ ≠ 0 := by
  have hi := i.2
  have h := hw 2 (by omega) (by omega)
  rwa [weight_two] at h

section Powers

variable {z : K} (hz0 : z ≠ 0) {r n : ℕ} (hr : n < r)
  (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (ℓ : ℕ)

include hz0 hr hw

/-- The powers of the normal form of a positive letter: `q + (-z²) ^ m p`, for the idempotent
`p = e_i / δ` and `q = 1 - p`. -/
theorem normLetter_true_pow (i : Fin (n - 1)) (m : ℕ) :
    normLetter z r n ℓ (i, true) ^ m =
      (1 - proj (-z - z⁻¹) r n ℓ i) + (-z ^ 2) ^ m • proj (-z - z⁻¹) r n ℓ i := by
  have hδ : -z - z⁻¹ ≠ 0 := loop_ne_zero_of_weight hr hw i
  have h1 : (1 : K) + z * (-z - z⁻¹) = -z ^ 2 := by
    field_simp
    ring
  have h := smul_one_add_smul_pow hδ (tl_mul_self (ℓ := ℓ) hr hw i) 1 z m
  rw [one_smul, one_pow, one_smul, h1] at h
  unfold normLetter proj
  rw [if_pos rfl, tlOrZero_of_lt _ r n ℓ i.2]
  exact h

/-- The powers of the normal form of a negative letter: `p + (-z²) ^ m q`, for the idempotent
`p = e_i / δ` and `q = 1 - p`. -/
theorem normLetter_false_pow (i : Fin (n - 1)) (m : ℕ) :
    normLetter z r n ℓ (i, false) ^ m =
      proj (-z - z⁻¹) r n ℓ i + (-z ^ 2) ^ m • (1 - proj (-z - z⁻¹) r n ℓ i) := by
  have hδ : -z - z⁻¹ ≠ 0 := loop_ne_zero_of_weight hr hw i
  have h1 : -z ^ 2 + -z * (-z - z⁻¹) = 1 := by
    field_simp
    ring
  have h := smul_one_add_smul_pow hδ (tl_mul_self (ℓ := ℓ) hr hw i) (-z ^ 2) (-z) m
  rw [h1, one_pow, one_smul] at h
  unfold normLetter proj
  rw [if_neg Bool.false_ne_true, tlOrZero_of_lt _ r n ℓ i.2]
  refine Eq.trans ?_ (h.trans (add_comm _ _))
  congr 1
  rw [neg_smul, neg_smul, sub_eq_add_neg]

end Powers

/-! ### The polynomial of a word -/

/-- The number of letters of a word, written as numbers, whose sign is not the one of the parity
of their index: those that `JonesCounting.altWordNat` replaces. -/
def wrongCount (W : List (ℕ × Bool)) : ℕ :=
  W.countP fun x => x.2 != decide (x.1 % 2 = 0)

/-- The polynomial of a letter for the inner interpolation: a letter whose sign is that of the
parity of its index is constant; a positive letter at an odd index is `p - z⁶ T q`, the normal
form of `4 j + 3` negative letters at `T = (z⁸) ^ j`; a negative letter at an even index is
`q - z⁶ T p`. -/
noncomputable def altLetterPoly (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool) :
    Matrix (Path r n ℓ) (Path r n ℓ) K[X] :=
  if x.2 = decide (x.1.val % 2 = 0) then (normLetter z r n ℓ x).map Polynomial.C
  else if x.2 then
    (proj (-z - z⁻¹) r n ℓ x.1).map Polynomial.C -
      (Polynomial.C (z ^ 6) * Polynomial.X) •
        (1 - proj (-z - z⁻¹) r n ℓ x.1).map Polynomial.C
  else
    (1 - proj (-z - z⁻¹) r n ℓ x.1).map Polynomial.C -
      (Polynomial.C (z ^ 6) * Polynomial.X) • (proj (-z - z⁻¹) r n ℓ x.1).map Polynomial.C

/-- The polynomial of a word for the inner interpolation. -/
noncomputable def altPoly (z : K) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Path r n ℓ) (Path r n ℓ) K[X] :=
  (w.map (altLetterPoly z r n ℓ)).prod

/-- The polynomial of a word with a first letter. -/
theorem altPoly_cons (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) :
    altPoly z r n ℓ (x :: w) = altLetterPoly z r n ℓ x * altPoly z r n ℓ w := by
  unfold altPoly
  rw [List.map_cons, List.prod_cons]

/-- The value at `t` of the polynomial of a letter. -/
theorem altLetterPoly_map_eval (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool) (t : K) :
    (altLetterPoly z r n ℓ x).map (Polynomial.eval t) =
      if x.2 = decide (x.1.val % 2 = 0) then normLetter z r n ℓ x
      else if x.2 then
        proj (-z - z⁻¹) r n ℓ x.1 - (z ^ 6 * t) • (1 - proj (-z - z⁻¹) r n ℓ x.1)
      else (1 - proj (-z - z⁻¹) r n ℓ x.1) - (z ^ 6 * t) • proj (-z - z⁻¹) r n ℓ x.1 := by
  unfold altLetterPoly
  split_ifs <;> ext a b <;>
    simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      apply_ite (Polynomial.eval t)]

/-- The value at `t` of the polynomial of a word with a first letter. -/
theorem altPoly_cons_map_eval (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool)
    (w : List (Fin (n - 1) × Bool)) (t : K) :
    (altPoly z r n ℓ (x :: w)).map (Polynomial.eval t) =
      (altLetterPoly z r n ℓ x).map (Polynomial.eval t) *
        (altPoly z r n ℓ w).map (Polynomial.eval t) := by
  rw [altPoly_cons]
  exact Matrix.map_mul (f := Polynomial.evalRingHom t)

/-- **The normal form of the alternating word.** The normal form of the alternating word
`JonesCounting.altWord (j + 1) w`, in which every letter of the wrong sign is replaced by
`4 j + 3` letters of the other sign, is the polynomial of `w` at `(z⁸) ^ j`. -/
theorem normWordMatrix_altWord {z : K} (hz0 : z ≠ 0) {r n ℓ : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (j : ℕ)
    (w : List (Fin (n - 1) × Bool)) :
    normWordMatrix z r n ℓ (altWord (j + 1) w) =
      (altPoly z r n ℓ w).map (Polynomial.eval ((z ^ 8) ^ j)) := by
  induction w with
  | nil =>
    change (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) = (1 : Matrix _ _ K[X]).map _
    rw [Matrix.map_one _ (Polynomial.eval_zero) (Polynomial.eval_one)]
  | cons x w ih =>
    rw [altWord_cons, normWordMatrix_append, ih, altPoly_cons_map_eval, altLetterPoly_map_eval]
    congr 1
    have e : 4 * (j + 1) - 1 = 2 * (2 * j + 1) + 1 := by omega
    have hpow : (-z ^ 2) ^ (4 * (j + 1) - 1) = -(z ^ 6 * (z ^ 8) ^ j) := by
      rw [e, pow_succ, pow_mul, neg_sq]
      ring
    obtain ⟨i, b⟩ := x
    split_ifs with h1 h2
    · unfold normWordMatrix
      rw [List.map_singleton, List.prod_singleton]
    · change b = true at h2
      subst h2
      rw [normWordMatrix_replicate, Bool.not_true, normLetter_false_pow hz0 hr hw, hpow,
        neg_smul, ← sub_eq_add_neg]
    · have h2' : b = false := by simpa using h2
      subst h2'
      rw [normWordMatrix_replicate, Bool.not_false, normLetter_true_pow hz0 hr hw, hpow,
        neg_smul, ← sub_eq_add_neg]

/-- **The polynomial of a word at `z⁻⁸`.** At `z⁻⁸` the polynomial of `w` is the normal form of
`w` times `-z⁻²` for each letter of the wrong sign. -/
theorem altPoly_map_eval_inv {z : K} (hz0 : z ≠ 0) {r n ℓ : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (w : List (Fin (n - 1) × Bool)) :
    (altPoly z r n ℓ w).map (Polynomial.eval (z ^ 8)⁻¹) =
      (-z⁻¹ ^ 2) ^ wrongCount (natWord w) • normWordMatrix z r n ℓ w := by
  induction w with
  | nil =>
    change (1 : Matrix _ _ K[X]).map _ = (-z⁻¹ ^ 2) ^ 0 • (1 : Matrix (Path r n ℓ) _ K)
    rw [Matrix.map_one _ (Polynomial.eval_zero) (Polynomial.eval_one), pow_zero, one_smul]
  | cons x w ih =>
    have hcount : wrongCount (natWord (x :: w)) =
        wrongCount (natWord w) + if x.2 = decide (x.1.val % 2 = 0) then 0 else 1 := by
      unfold wrongCount natWord
      rw [List.map_cons, List.countP_cons]
      congr 1
      by_cases h : x.2 = decide (x.1.val % 2 = 0) <;> simp [h]
    have ht : z ^ 6 * (z ^ 8)⁻¹ = z⁻¹ ^ 2 := by
      field_simp
    rw [altPoly_cons_map_eval, ih, altLetterPoly_map_eval, normWordMatrix_cons, hcount, ht]
    obtain ⟨i, b⟩ := x
    have hT := normLetter_true_pow hz0 hr hw ℓ i 1
    have hF := normLetter_false_pow hz0 hr hw ℓ i 1
    rw [pow_one, pow_one] at hT hF
    have hzz : z⁻¹ ^ 2 * z ^ 2 = 1 := by
      field_simp
    split_ifs with h1 h2
    · rw [add_zero, Matrix.mul_smul]
    · change b = true at h2
      subst h2
      have key : proj (-z - z⁻¹) r n ℓ i - z⁻¹ ^ 2 • (1 - proj (-z - z⁻¹) r n ℓ i) =
          (-z⁻¹ ^ 2) • normLetter z r n ℓ (i, true) := by
        rw [hT, smul_add, smul_smul, neg_mul_neg, hzz, one_smul, neg_smul, sub_eq_add_neg,
          add_comm]
      rw [key, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']
    · have h2' : b = false := by simpa using h2
      subst h2'
      have key : (1 - proj (-z - z⁻¹) r n ℓ i) - z⁻¹ ^ 2 • proj (-z - z⁻¹) r n ℓ i =
          (-z⁻¹ ^ 2) • normLetter z r n ℓ (i, false) := by
        rw [hF, smul_add, smul_smul, neg_mul_neg, hzz, one_smul, neg_smul, sub_eq_add_neg,
          add_comm]
      rw [key, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ']

/-- The entries of the polynomial of a letter have degree at most one, and degree zero when the
sign of the letter is that of the parity of its index. -/
theorem natDegree_altLetterPoly_le (z : K) (r n ℓ : ℕ) (x : Fin (n - 1) × Bool)
    (P P' : Path r n ℓ) :
    (altLetterPoly z r n ℓ x P P').natDegree ≤
      if x.2 = decide (x.1.val % 2 = 0) then 0 else 1 := by
  have hC : ∀ a b : K, (Polynomial.C a - Polynomial.C (z ^ 6) * Polynomial.X * Polynomial.C b :
      K[X]).natDegree ≤ 1 := by
    intro a b
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_C]
      exact Nat.zero_le 1
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, add_zero]
      exact Polynomial.natDegree_C_mul_le _ _ |>.trans Polynomial.natDegree_X_le
  unfold altLetterPoly
  split_ifs
  · rw [Matrix.map_apply, Polynomial.natDegree_C]
  · exact hC _ _
  · exact hC _ _

/-- **The degree of the polynomial of a word.** The entries of the polynomial of `w` have degree
at most the number of letters of the wrong sign. -/
theorem natDegree_altPoly_le (z : K) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool))
    (P P' : Path r n ℓ) :
    (altPoly z r n ℓ w P P').natDegree ≤ wrongCount (natWord w) := by
  induction w generalizing P P' with
  | nil =>
    change ((1 : Matrix (Path r n ℓ) (Path r n ℓ) K[X]) P P').natDegree ≤ _
    rw [Matrix.one_apply]
    split_ifs
    · rw [Polynomial.natDegree_one]
      exact Nat.zero_le _
    · rw [Polynomial.natDegree_zero]
      exact Nat.zero_le _
  | cons x w ih =>
    have hcount : wrongCount (natWord (x :: w)) =
        (if x.2 = decide (x.1.val % 2 = 0) then 0 else 1) + wrongCount (natWord w) := by
      unfold wrongCount natWord
      rw [List.map_cons, List.countP_cons, add_comm]
      congr 1
      by_cases h : x.2 = decide (x.1.val % 2 = 0) <;> simp [h]
    rw [altPoly_cons, Matrix.mul_apply, hcount]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun Q _ => ?_
    exact Polynomial.natDegree_mul_le.trans
      (add_le_add (natDegree_altLetterPoly_le z r n ℓ x P Q) (ih Q P'))

end JonesRep.Generic
