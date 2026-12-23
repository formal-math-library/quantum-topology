/-
Words in finitely many letters, and how words in two alphabets are shuffled.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Words in finitely many letters

The exponential series of a function of words has as its coefficient of `X ^ r` the sum of the
values at the words of length `r`, divided by `r!`.  The series of two functions of words in
disjoint alphabets have as their product the series of the product at the words in both alphabets.

## Main definitions

* `GromovWitten.words S r`: the words of length `r` in the letters of `S`.
* `GromovWitten.wordSeries S F`: the exponential series of a function `F` of words.

## Main results

* `GromovWitten.sum_pow_eq_sum_words`: the power of a sum is the sum over the words.
* `GromovWitten.wordSeries_mul_wordSeries`: words in two alphabets.
-/

open Finset

namespace GromovWitten

variable {X : Type*}

/-- The words of length `r` in the letters of a finite set. -/
def words (S : Finset X) : ℕ → Finset (List X)
  | 0 => {[]}
  | r + 1 => (S ×ˢ words S r).map
    ⟨fun p => p.1 :: p.2, fun _ _ h => Prod.ext_iff.2 (List.cons.inj h)⟩

/-- A word of length `r` in the letters of `S`. -/
theorem mem_words {S : Finset X} : ∀ {r : ℕ} {w : List X},
    w ∈ words S r ↔ w.length = r ∧ ∀ x ∈ w, x ∈ S
  | 0, w => by
    rw [words, mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, And.left⟩
  | r + 1, [] => by simp [words]
  | r + 1, x :: w => by
    simp only [words, mem_map, mem_product, Prod.exists, mem_words, List.length_cons,
      List.mem_cons, forall_eq_or_imp, add_left_inj]
    constructor
    · rintro ⟨y, v, ⟨hy, hv⟩, h⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨hv.1, hy, hv.2⟩
    · exact fun h => ⟨x, w, ⟨h.2.1, h.1, h.2.2⟩, rfl⟩

/-- The sum over the words of length `r + 1`, by their first letter. -/
theorem sum_words_succ {M : Type*} [AddCommMonoid M] (S : Finset X) (r : ℕ) (f : List X → M) :
    ∑ w ∈ words S (r + 1), f w = ∑ x ∈ S, ∑ w ∈ words S r, f (x :: w) := by
  rw [words, sum_map, sum_product]
  rfl

/-- The power of a sum is the sum over the words of the products. -/
theorem sum_pow_eq_sum_words {A : Type*} [Semiring A] (S : Finset X) (g : X → A) (r : ℕ) :
    (∑ x ∈ S, g x) ^ r = ∑ w ∈ words S r, (w.map g).prod := by
  induction r with
  | zero => simp [words]
  | succ r ih =>
    rw [pow_succ', ih, sum_words_succ, sum_mul]
    exact sum_congr rfl fun x _ => by simp [mul_sum]

/-- The sum over the words in the images of letters. -/
theorem sum_words_map {Y M : Type*} [AddCommMonoid M] (S : Finset X) (e : X ↪ Y) (r : ℕ)
    (f : List Y → M) : ∑ w ∈ words (S.map e) r, f w = ∑ w ∈ words S r, f (w.map e) := by
  induction r generalizing f with
  | zero => simp [words]
  | succ r ih =>
    rw [sum_words_succ, sum_words_succ, sum_map]
    exact sum_congr rfl fun x _ => ih fun w => f (e x :: w)

section Series

variable {K : Type*} [Field K] [CharZero K]

/-- The exponential series of a function of words. -/
noncomputable def wordSeries (S : Finset X) (F : List X → K) : PowerSeries K :=
  PowerSeries.mk fun r => (∑ w ∈ words S r, F w) / r.factorial

omit [CharZero K] in
/-- The series in a smaller alphabet, when the function vanishes at the other words. -/
theorem wordSeries_congr {S T : Finset X} (h : S ⊆ T) {F G : List X → K}
    (h1 : ∀ v : List X, (∀ x ∈ v, x ∈ S) → F v = G v)
    (h2 : ∀ v : List X, (∀ x ∈ v, x ∈ T) → G v ≠ 0 → ∀ x ∈ v, x ∈ S) :
    wordSeries S F = wordSeries T G := by
  ext r
  rw [wordSeries, wordSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    sum_congr rfl fun v hv => h1 v (mem_words.1 hv).2]
  refine congrArg (· / _) (sum_subset (fun v hv => ?_) fun v hv hv' => ?_)
  · exact mem_words.2 ⟨(mem_words.1 hv).1, fun x hx => h ((mem_words.1 hv).2 x hx)⟩
  · by_contra h0
    exact hv' (mem_words.2 ⟨(mem_words.1 hv).1, h2 v (mem_words.1 hv).2 h0⟩)

/-- The coefficients of the series, by the first letter. -/
theorem coeff_succ_wordSeries (S : Finset X) (F : List X → K) (r : ℕ) :
    PowerSeries.coeff (r + 1) (wordSeries S F) * (r + 1) =
      ∑ x ∈ S, PowerSeries.coeff r (wordSeries S fun w => F (x :: w)) := by
  simp only [wordSeries, PowerSeries.coeff_mk, sum_words_succ, ← sum_div, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_succ]
  have h1 : (r : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero r
  have h2 : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  field_simp

/-- The derivative of the series of a function of words takes off the first letter. -/
theorem derivative_wordSeries (S : Finset X) (F : List X → K) :
    PowerSeries.derivative K (wordSeries S F) = ∑ x ∈ S, wordSeries S fun w => F (x :: w) := by
  ext r
  rw [PowerSeries.coeff_derivative, coeff_succ_wordSeries, map_sum]

/-- **Words in two alphabets.** -/
theorem wordSeries_mul_wordSeries [DecidableEq X] {S T : Finset X} (h : Disjoint S T)
    (F G : List X → K) :
    wordSeries S F * wordSeries T G =
      wordSeries (S ∪ T) fun w => F (w.filter (· ∈ S)) * G (w.filter (· ∈ T)) := by
  ext r
  induction r generalizing F G with
  | zero => simp [wordSeries, words, PowerSeries.coeff_mul]
  | succ r ih =>
    refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero r : (r : K) + 1 ≠ 0) ?_
    rw [coeff_succ_wordSeries, ← PowerSeries.coeff_derivative, Derivation.leibniz,
      derivative_wordSeries, derivative_wordSeries, sum_union h]
    simp only [smul_eq_mul, mul_sum, map_add, map_sum]
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      rw [mul_comm, ih]
      simp [hx, disjoint_left.1 h hx]
    · refine sum_congr rfl fun x hx => ?_
      rw [ih]
      simp [hx, disjoint_right.1 h hx]

end Series

end GromovWitten
