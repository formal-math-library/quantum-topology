/-
The coloured Jones polynomial of two braid words on overlapping strands.
-/
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.YangBaxter.BlockSum

/-!
# Two braid words on overlapping strands

Let `w₁` be a braid word on `m + r` strands and `w₂` a word on `r + n` strands, and let the second
word be performed after the first one on its last `r` strands and `n` new ones.  If the operator on
`r` strands that is left when the last `n` strands of `w₂` are closed up is a scalar, the coloured
Jones polynomial of the whole word is a multiple of that of `w₁`.  For `r = 1` this is the
multiplicativity under connected sum (`ColoredJones.normalized_blockSum`), where the operator is
always a scalar.

* `JonesUnknot.sum_blockMatrix_mul_append`: the partial trace of the product of two operators on
  overlapping tensor factors.
* `JonesUnknot.normalized_append_map_shiftLetter`: the coloured Jones polynomial of the whole word.
-/

open LaurentPolynomial

namespace JonesUnknot

open Braid ColoredJones
open YangBaxter hiding wordExponent

variable {k : Type*} {N m r n : ℕ}

/-- The first block of two labellings put side by side. -/
theorem tupleBlock_zero_append (a : Fin (m + r) → Fin N) (t : Fin n → Fin N) :
    tupleBlock 0 (by omega) (Fin.append a t) = a := by
  funext j
  simp only [tupleBlock]
  rw [← Fin.append_left a t j]
  exact congrArg _ (Fin.ext (by simp))

/-- The second block of two labellings put side by side. -/
theorem tupleBlock_append (a : Fin (m + r) → Fin N) (t : Fin n → Fin N) :
    tupleBlock m (by omega) (Fin.append a t) = Fin.append (fun j => a (Fin.natAdd m j)) t := by
  funext j
  simp only [tupleBlock]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left, ← Fin.append_left a t (Fin.natAdd m i)]
    exact congrArg _ (Fin.ext (by simp))
  · rw [Fin.append_right, ← Fin.append_right a t i]
    exact congrArg _ (Fin.ext (by simp [add_assoc]))

/-- An operator on the first block, between labellings put side by side. -/
theorem blockMatrix_zero_append [Zero k]
    (A : Matrix (Fin (m + r) → Fin N) (Fin (m + r) → Fin N) k) (a c : Fin (m + r) → Fin N)
    (t u : Fin n → Fin N) :
    blockMatrix 0 (by omega : 0 + (m + r) ≤ m + r + n) A (Fin.append a t) (Fin.append c u) =
      if t = u then A a c else 0 := by
  simp only [blockMatrix, tupleBlock_zero_append]
  refine if_congr ⟨fun h => funext fun i => ?_, ?_⟩ rfl rfl
  · simpa using h (Fin.natAdd (m + r) i) (Or.inr (by simp))
  · rintro rfl j
    refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) j
    · have := i.isLt
      simp at hi
      omega
    · simp

/-- An operator on the second block, between labellings put side by side. -/
theorem blockMatrix_append [Zero k]
    (B : Matrix (Fin (r + n) → Fin N) (Fin (r + n) → Fin N) k) (c b : Fin (m + r) → Fin N)
    (u t : Fin n → Fin N) :
    blockMatrix m (by omega : m + (r + n) ≤ m + r + n) B (Fin.append c u) (Fin.append b t) =
      if ∀ j : Fin m, c (Fin.castAdd r j) = b (Fin.castAdd r j) then
        B (Fin.append (fun j => c (Fin.natAdd m j)) u)
          (Fin.append (fun j => b (Fin.natAdd m j)) t)
      else 0 := by
  simp only [blockMatrix, tupleBlock_append]
  refine if_congr ⟨fun h i => ?_, fun h j => ?_⟩ rfl rfl
  · simpa using h (Fin.castAdd n (Fin.castAdd r i)) (Or.inl (by simp))
  · induction j using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => intro; simpa using h i
      | right i =>
        intro hi
        have := i.isLt
        simp at hi
        omega
    | right i =>
      intro hi
      have := i.isLt
      simp at hi
      omega

/-- A sum over the labellings of `m + n` strands as a double sum. -/
theorem sum_append [AddCommMonoid k] (F : (Fin (m + n) → Fin N) → k) :
    ∑ b, F b = ∑ a : Fin m → Fin N, ∑ t : Fin n → Fin N, F (Fin.append a t) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv m n) F, Fintype.sum_prod_type]
  rfl

/-- **Two operators that overlap in some tensor factors.**  Let `A` act on the first `m + r`
tensor factors and `B` on the last `r + n` ones.  If the partial trace of `B` over its last `n`
tensor factors, with weights `D`, is the scalar `c` on the `r` common factors, then the partial
trace of the product over the same factors is `c` times `A`. -/
theorem sum_blockMatrix_mul_append [CommSemiring k]
    (A : Matrix (Fin (m + r) → Fin N) (Fin (m + r) → Fin N) k)
    (B : Matrix (Fin (r + n) → Fin N) (Fin (r + n) → Fin N) k) (D : (Fin n → Fin N) → k) {c : k}
    (hB : ∀ x y : Fin r → Fin N,
      ∑ t, B (Fin.append x t) (Fin.append y t) * D t = if x = y then c else 0)
    (a b : Fin (m + r) → Fin N) :
    ∑ t, (blockMatrix 0 (by omega : 0 + (m + r) ≤ m + r + n) A *
      blockMatrix m (by omega : m + (r + n) ≤ m + r + n) B) (Fin.append a t) (Fin.append b t) *
        D t = A a b * c := by
  have hentry : ∀ t : Fin n → Fin N, (blockMatrix 0 (by omega : 0 + (m + r) ≤ m + r + n) A *
      blockMatrix m (by omega : m + (r + n) ≤ m + r + n) B) (Fin.append a t) (Fin.append b t) =
        ∑ e, A a e * if ∀ j : Fin m, e (Fin.castAdd r j) = b (Fin.castAdd r j) then
          B (Fin.append (fun j => e (Fin.natAdd m j)) t)
            (Fin.append (fun j => b (Fin.natAdd m j)) t) else 0 := by
    intro t
    rw [Matrix.mul_apply, sum_append]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [blockMatrix_zero_append, blockMatrix_append]
    rw [Finset.sum_eq_single t]
    · rw [if_pos rfl]
    · intro u _ hu
      rw [if_neg (Ne.symm hu), zero_mul]
    · intro ht
      exact absurd (Finset.mem_univ _) ht
  simp only [hentry, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single b]
  · simp only [implies_true, if_true, mul_assoc, ← Finset.mul_sum, hB]
  · intro e _ he
    by_cases h : ∀ j : Fin m, e (Fin.castAdd r j) = b (Fin.castAdd r j)
    · simp only [if_pos h, mul_assoc, ← Finset.mul_sum, hB]
      rw [if_neg, mul_zero]
      intro h'
      refine he (funext fun j => Fin.addCases h (fun i => congrFun h' i) j)
    · simp only [if_neg h, mul_zero, zero_mul, Finset.sum_const_zero]
  · intro hb
    exact absurd (Finset.mem_univ _) hb

/-- **A tangle that acts as a scalar.**  Let `w₂` be a word on `r + n` strands.  If closing up its
last `n` strands leaves the scalar `c` on the other `r` strands, then a word `w₁` with `w₂` put on
its last `r` strands and `n` new ones has the coloured Jones polynomial of `w₁` times `c`, up to the
power of `T` that removes the framing. -/
theorem normalized_append_map_shiftLetter (N : ℕ) (h0 : m + r ≠ 0)
    (w₁ : List (Fin (m + r - 1) × Bool)) (w₂ : List (Fin (r + n - 1) × Bool))
    {c : ℤ[T;T⁻¹]}
    (h : ∀ x y : Fin r → Fin N, ∑ t : Fin n → Fin N,
      braidMatrix N (r + n) w₂ (Fin.append x t) (Fin.append y t) *
        T (-(2 * (((N : ℤ) - 1) * n - 2 * ∑ j, ((t j : ℕ) : ℤ)))) = if x = y then c else 0) :
    normalized N (m + r + n)
        (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter m (by omega))) =
      T (((N : ℤ) ^ 2 - 1) * wordExponent w₂) * c * normalized N (m + r) w₁ := by
  have hM : braidMatrix N (m + r + n)
      (w₁.map (shiftLetter 0 (by omega)) ++ w₂.map (shiftLetter m (by omega))) =
      blockMatrix 0 (by omega) (braidMatrix N (m + r) w₁) *
        blockMatrix m (by omega) (braidMatrix N (r + n) w₂) := by
    unfold braidMatrix
    rw [wordMatrix_append, wordMatrix_map_shiftLetter, wordMatrix_map_shiftLetter]
  have he : wordExponent (w₁.map (shiftLetter 0 (by omega : 0 + (m + r) ≤ m + r + n)) ++
      w₂.map (shiftLetter m (by omega : m + (r + n) ≤ m + r + n))) =
      wordExponent w₁ + wordExponent w₂ := by
    unfold wordExponent
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl
  have hc : ∀ (a : Fin (m + r) → Fin N) (t : Fin n → Fin N),
      (∀ j : Fin (m + r + n), j.val = 0 → (Fin.append a t j).val = 0) ↔
        ∀ j : Fin (m + r), j.val = 0 → (a j).val = 0 := by
    intro a t
    refine ⟨fun h j hj => ?_, fun h j => ?_⟩
    · simpa using h (Fin.castAdd n j) hj
    · induction j using Fin.addCases with
      | left i => simpa using h i
      | right i =>
        intro hi
        simp only [Fin.val_natAdd] at hi
        omega
  rw [normalized_eq_brokenTrace N (by omega), normalized_eq_brokenTrace N h0, brokenTrace,
    brokenTrace, he, hM, sum_append]
  simp only [hc]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ∀ j : Fin (m + r), j.val = 0 → (a j).val = 0
  · simp only [if_pos ha]
    have key := sum_blockMatrix_mul_append (m := m) (braidMatrix N (m + r) w₁)
      (braidMatrix N (r + n) w₂) _ h a a
    have hT : ∀ t : Fin n → Fin N,
        (T (-(2 * (((N : ℤ) - 1) * (((m + r + n : ℕ) : ℤ) - 1) -
          2 * ∑ j, (((Fin.append a t j : Fin N) : ℕ) : ℤ)))) : ℤ[T;T⁻¹]) =
          T (-(2 * (((N : ℤ) - 1) * n - 2 * ∑ j, ((t j : ℕ) : ℤ)))) *
            T (-(2 * (((N : ℤ) - 1) * (((m + r : ℕ) : ℤ) - 1) - 2 * ∑ j, ((a j : ℕ) : ℤ)))) := by
      intro t
      rw [← T_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      congr 1
      push_cast
      ring
    simp only [hT, ← mul_assoc, ← Finset.sum_mul, key]
    rw [mul_add, T_add]
    ring
  · simp only [if_neg ha, Finset.sum_const_zero, mul_zero]

end JonesUnknot
