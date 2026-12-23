import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Continuants of norm strings

A string `l` of norms gives the product of the matrices `!![a, -1; 1, 0]`.  Its first column holds
the numerator and the denominator of the Hirzebruch–Jung continued fraction of `l`, its second
column the negatives of those of `l` without its last entry.

## Main definitions

* `Greene.contMat l`: the product of the matrices of the entries of `l`.
* `Greene.num l`, `Greene.den l`: numerator and denominator.
* `Greene.tailTwos x c`: the string `x, 2, …, 2` of length `c`.
-/

namespace Greene

open Matrix

/-- The product of the two by two matrices of a string of norms. -/
def contMat (l : List ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  (l.map fun a => !![a, -1; 1, 0]).prod

/-- The numerator of the continued fraction of a string. -/
def num (l : List ℤ) : ℤ :=
  contMat l 0 0

/-- The denominator of the continued fraction of a string. -/
def den (l : List ℤ) : ℤ :=
  contMat l 1 0

/-- The matrix of the empty string. -/
@[simp] theorem contMat_nil : contMat [] = !![1, 0; 0, 1] := by
  simp [contMat, Matrix.one_fin_two]

/-- The matrix of a string by its first entry. -/
theorem contMat_cons (a : ℤ) (l : List ℤ) :
    contMat (a :: l) = !![a, -1; 1, 0] * contMat l := by
  simp [contMat]

/-- The matrix of a concatenation. -/
theorem contMat_append (l m : List ℤ) : contMat (l ++ m) = contMat l * contMat m := by
  simp [contMat, List.map_append, List.prod_append]

/-- The matrix of a run of twos. -/
theorem contMat_replicate_two (t : ℕ) :
    contMat (List.replicate t 2) = !![(t : ℤ) + 1, -t; t, 1 - t] := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, contMat_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The numerator of the empty string is one. -/
@[simp] theorem num_nil : num [] = 1 := by simp [num]

/-- The denominator of the empty string is zero. -/
@[simp] theorem den_nil : den [] = 0 := by simp [den]

/-- The numerator by the first entry. -/
theorem num_cons (a : ℤ) (l : List ℤ) : num (a :: l) = a * num l - den l := by
  simp [num, den, contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The denominator is the numerator of the tail. -/
theorem den_cons (a : ℤ) (l : List ℤ) : den (a :: l) = num l := by
  simp [num, den, contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- The numerator of a string followed by one more entry is the recursion for the partial
numerators. -/
theorem num_concat (l : List ℤ) (a : ℤ) : num (l ++ [a]) = a * num l + contMat l 0 1 := by
  simp [num, contMat_append, contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The numerator of the string without its last entry is the negative of the upper right
entry. -/
theorem contMat_concat_zero_one (l : List ℤ) (a : ℤ) : contMat (l ++ [a]) 0 1 = -num l := by
  simp [num, contMat_append, contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- The denominator of the string without its last entry is the negative of the lower right
entry. -/
theorem contMat_concat_one_one (l : List ℤ) (a : ℤ) : contMat (l ++ [a]) 1 1 = -den l := by
  simp [den, contMat_append, contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every matrix of a string has determinant one. -/
theorem contMat_det (l : List ℤ) :
    contMat l 0 0 * contMat l 1 1 - contMat l 0 1 * contMat l 1 0 = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [contMat_cons, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination ih

/-- Numerator and denominator are coprime. -/
theorem isCoprime_num_den (l : List ℤ) : IsCoprime (num l) (den l) :=
  ⟨contMat l 1 1, -contMat l 0 1, by simp only [num, den]; linear_combination contMat_det l⟩

/-- Reversing a string transposes its matrix up to the signs off the diagonal. -/
theorem contMat_reverse (l : List ℤ) :
    contMat l.reverse = !![contMat l 0 0, -contMat l 1 0; -contMat l 0 1, contMat l 1 1] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, contMat_append, ih, contMat_cons, contMat_cons, contMat_nil]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- A string and its reversal have the same numerator. -/
theorem num_reverse (l : List ℤ) : num l.reverse = num l := by
  simp [num, contMat_reverse]

/-- The denominator of a reversed string is the negative of the upper right entry. -/
theorem den_reverse (l : List ℤ) : den l.reverse = -contMat l 0 1 := by
  simp [den, contMat_reverse]

/-- The product of a denominator and that of the reversed string is one modulo the numerator. -/
theorem num_dvd_den_mul_den_reverse (l : List ℤ) : num l ∣ den l * den l.reverse - 1 :=
  ⟨-contMat l 1 1, by
    rw [den_reverse]; simp only [num, den]; linear_combination contMat_det l⟩

/-- The first column of the matrix of a concatenation. -/
theorem num_append (l m : List ℤ) : num (l ++ m) = num l * num m + contMat l 0 1 * den m := by
  simp [num, den, contMat_append, Matrix.mul_apply, Fin.sum_univ_two]

/-- The denominator of a concatenation. -/
theorem den_append (l m : List ℤ) : den (l ++ m) = den l * num m + contMat l 1 1 * den m := by
  simp [num, den, contMat_append, Matrix.mul_apply, Fin.sum_univ_two]

/-- The numerator of a run of twos followed by a string. -/
theorem num_replicate_two_append (t : ℕ) (l : List ℤ) :
    num (List.replicate t 2 ++ l) = ((t : ℤ) + 1) * num l - t * den l := by
  rw [num_append]
  simp [num, den, contMat_replicate_two]
  ring

/-- The denominator of a run of twos followed by a string. -/
theorem den_replicate_two_append (t : ℕ) (l : List ℤ) :
    den (List.replicate t 2 ++ l) = (t : ℤ) * num l + (1 - t) * den l := by
  rw [den_append]
  simp [num, den, contMat_replicate_two]

/-- The numerator of a run of twos. -/
theorem num_replicate_two (t : ℕ) : num (List.replicate t 2) = (t : ℤ) + 1 := by
  simp [num, contMat_replicate_two]

/-- The denominator of a run of twos. -/
theorem den_replicate_two (t : ℕ) : den (List.replicate t 2) = (t : ℤ) := by
  simp [den, contMat_replicate_two]

/-- For entries at least two the numerator exceeds the denominator, which is not negative. -/
theorem den_nonneg_and_lt_num (l : List ℤ) (h : ∀ a ∈ l, (2 : ℤ) ≤ a) :
    0 ≤ den l ∧ den l < num l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h0, h1⟩ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    rw [num_cons, den_cons]
    exact ⟨by linarith, by nlinarith⟩

/-- For entries at least two the numerator is positive. -/
theorem num_pos (l : List ℤ) (h : ∀ a ∈ l, (2 : ℤ) ≤ a) : 0 < num l :=
  (den_nonneg_and_lt_num l h).1.trans_lt (den_nonneg_and_lt_num l h).2

/-- The numerator of a non-empty string with entries at least two is at least two. -/
theorem two_le_num (l : List ℤ) (h : ∀ a ∈ l, (2 : ℤ) ≤ a) (hl : l ≠ []) : 2 ≤ num l := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  have ht := num_pos t fun b hb => h b (List.mem_cons_of_mem a hb)
  have := (den_nonneg_and_lt_num (a :: t) h).2
  rw [den_cons] at this
  omega

/-- Strings with entries at least two are determined by numerator and denominator. -/
theorem eq_of_num_eq_of_den_eq : ∀ (l m : List ℤ), (∀ a ∈ l, (2 : ℤ) ≤ a) →
    (∀ a ∈ m, (2 : ℤ) ≤ a) → num l = num m → den l = den m → l = m
  | [], [], _, _, _, _ => rfl
  | [], b :: m, _, hm, hn, _ => by
    have := two_le_num (b :: m) hm (List.cons_ne_nil b m)
    rw [num_nil] at hn; omega
  | a :: l, [], hl, _, hn, _ => by
    have := two_le_num (a :: l) hl (List.cons_ne_nil a l)
    rw [num_nil] at hn; omega
  | a :: l, b :: m, hl, hm, hn, hd => by
    have hl' : ∀ x ∈ l, (2 : ℤ) ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have hm' : ∀ x ∈ m, (2 : ℤ) ≤ x := fun x hx => hm x (List.mem_cons_of_mem b hx)
    rw [den_cons, den_cons] at hd
    rw [num_cons, num_cons, ← hd] at hn
    obtain ⟨l0, l1⟩ := den_nonneg_and_lt_num l hl'
    obtain ⟨m0, m1⟩ := den_nonneg_and_lt_num m hm'
    rw [← hd] at m1
    have hab : a = b := by
      rcases lt_trichotomy a b with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    subst hab
    rw [eq_of_num_eq_of_den_eq l m hl' hm' hd (by omega)]

/-- Every pair of coprime `0 ≤ q < p` is numerator and denominator of a string with entries at
least two. -/
theorem exists_string (p q : ℤ) (hq : 0 ≤ q) (hqp : q < p) (hc : IsCoprime p q) :
    ∃ l : List ℤ, (∀ a ∈ l, (2 : ℤ) ≤ a) ∧ num l = p ∧ den l = q := by
  induction hN : q.toNat using Nat.strong_induction_on generalizing p q with
  | _ N ih =>
    rcases hq.eq_or_lt with rfl | hq0
    · refine ⟨[], by simp, ?_, by simp⟩
      rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hc) with h | h
      · simp [h]
      · omega
    · set a := (p - 1) / q + 1 with ha
      have hdm := Int.mul_ediv_add_emod (p - 1) q
      have h0 := Int.emod_nonneg (p - 1) hq0.ne'
      have h1 := Int.emod_lt_of_pos (p - 1) hq0
      have hr : a * q - p = q - 1 - (p - 1) % q := by rw [ha]; linear_combination hdm
      have hc' : IsCoprime q (a * q - p) := by
        have := hc.symm.neg_right.add_mul_left_right a
        rwa [show -p + q * a = a * q - p by ring] at this
      obtain ⟨l, hl, hn, hd⟩ :=
        ih (a * q - p).toNat (by omega) q (a * q - p) (by omega) (by omega) hc' rfl
      refine ⟨a :: l, ?_, by rw [num_cons, hn, hd]; ring, by rw [den_cons, hn]⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have : 1 ≤ (p - 1) / q := Int.le_ediv_of_mul_le hq0 (by linarith)
        omega
      · exact hl x hx

/-- The string `x, 2, …, 2` of length `c`; it is empty for `c = 0`. -/
def tailTwos (x : ℤ) : ℕ → List ℤ
  | 0 => []
  | c + 1 => x :: List.replicate c 2

/-- The entries of the string `x, 2, …, 2` are at least two when `x` is. -/
theorem two_le_of_mem_tailTwos {x a : ℤ} {c : ℕ} (hx : 2 ≤ x) (ha : a ∈ tailTwos x c) :
    2 ≤ a := by
  cases c with
  | zero => simp [tailTwos] at ha
  | succ c =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hx
    · rw [List.eq_of_mem_replicate ha]

/-- The numerator of `x, 2, …, 2`. -/
theorem num_tailTwos (x : ℤ) (c : ℕ) : num (tailTwos x c) = (x - 1) * c + 1 := by
  cases c with
  | zero => simp [tailTwos]
  | succ c =>
    simp [tailTwos, num, contMat_cons, contMat_replicate_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- The denominator of `x, 2, …, 2`. -/
theorem den_tailTwos (x : ℤ) (c : ℕ) : den (tailTwos x c) = c := by
  cases c with
  | zero => simp [tailTwos]
  | succ c =>
    simp [tailTwos, den, contMat_cons, contMat_replicate_two, Matrix.mul_apply, Fin.sum_univ_two]

end Greene
