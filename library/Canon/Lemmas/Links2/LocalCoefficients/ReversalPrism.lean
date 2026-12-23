import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The prism between a simplex and the reversed simplex

The product of a simplex and an interval is divided into simplices such that one end is the simplex
and the other end is the simplex with the opposite order of the vertices.  This file has the
identity between the faces of these simplices and the simplices of the faces, with signs.

## Main definitions

* `Published2.LocalCoefficients.reversalSign n`: the sign of the reversal of `n + 1` vertices.

## Main results

* `Published2.LocalCoefficients.sum_reversal`: the identity.
-/

namespace Published2.LocalCoefficients

/-- Two double sums whose terms cancel in pairs, except for two terms. -/
theorem sum_add_sum_eq {G : Type*} [AddCommGroup G] (m : ℕ) (a b : ℕ → ℕ → G)
    (hA : ∀ i j, j ≤ i → i ≤ m → a (i + 1) j + b j i = 0)
    (hC : ∀ i j, i < j → j ≤ m + 1 → a i j + b (m + i + 2 - j) i = 0)
    (hT : ∀ i, i ≤ m → a (i + 1) (i + 1) + a i (m + 2) = 0) :
    ∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1), b j i +
      ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3), a i j =
        a 0 0 + a (m + 1) (m + 2) := by
  have h1 : ∀ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), a (i + 1) j =
      -∑ j ∈ Finset.range (i + 1), b j i := fun i hi => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => eq_neg_of_add_eq_zero_left (hA i j
      (by simpa [Nat.lt_succ_iff] using hj) (by simpa [Nat.lt_succ_iff] using hi))
  have h2 : ∀ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.Ico (i + 1) (m + 2), a i j =
      -∑ j ∈ Finset.Ico (i + 1) (m + 2), b j i := fun i hi => by
    have h := Finset.sum_Ico_reflect (fun j => b j i) (i + 1) (m := m + 2) (n := m + i + 2)
      (by omega)
    rw [show m + i + 2 + 1 - (m + 2) = i + 1 by omega,
      show m + i + 2 + 1 - (i + 1) = m + 2 by omega] at h
    rw [← h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => eq_neg_of_add_eq_zero_left ?_
    rw [Finset.mem_Ico] at hj
    exact hC i j hj.1 (by omega)
  have h3 : ∀ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3), a i j =
      ∑ j ∈ Finset.range i, a i j + ∑ j ∈ Finset.Ico (i + 1) (m + 2), a i j +
        (a i i + a i (m + 2)) := fun i hi => by
    rw [Finset.mem_range] at hi
    rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (show i ≤ m + 2 by omega),
      Finset.sum_eq_sum_Ico_succ_bot hi]
    abel
  have h4 : ∑ i ∈ Finset.range (m + 2), (a i i + a i (m + 2)) = a 0 0 + a (m + 1) (m + 2) := by
    have h := Finset.sum_eq_zero fun i (hi : i ∈ Finset.range (m + 1)) =>
      hT i (by simpa [Nat.lt_succ_iff] using hi)
    rw [Finset.sum_add_distrib] at h
    rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ _ (m + 1),
      add_add_add_comm, h, zero_add]
  have h5 : ∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1), b j i =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1), b j i +
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Ico (i + 1) (m + 2), b j i := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => (Finset.sum_range_add_sum_Ico _ ?_).symm
    rw [Finset.mem_range] at hi
    omega
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib, h4, h5,
    Finset.sum_range_succ' (fun i => ∑ j ∈ Finset.range i, a i j), Finset.sum_congr rfl h1,
    Finset.sum_congr rfl h2, Finset.sum_range_succ _ (m + 1), Finset.range_zero, Finset.sum_empty,
    Finset.Ico_self, Finset.sum_empty, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  abel

/-- The sign of the permutation that reverses the order of the vertices `0, …, n`. -/
def reversalSign (n : ℕ) : ℤ :=
  ∏ i ∈ Finset.range (n + 1), (-1) ^ i

/-- The sign for one more vertex. -/
theorem reversalSign_succ (n : ℕ) : reversalSign (n + 1) = reversalSign n * (-1) ^ (n + 1) :=
  Finset.prod_range_succ ..

/-- The sign is `1` or `-1`. -/
theorem reversalSign_mul_self (n : ℕ) : reversalSign n * reversalSign n = 1 := by
  rw [reversalSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The sign for a simplex composed of two. -/
theorem reversalSign_add (p q : ℕ) :
    reversalSign (p + q) = (-1) ^ (p * q) * (reversalSign p * reversalSign q) := by
  induction q with
  | zero => simp [reversalSign]
  | succ q ih =>
    rw [← add_assoc, reversalSign_succ, ih, reversalSign_succ, Nat.mul_succ]
    ring

/-- The inclusion of the face opposite to the vertex `j` of a simplex, on vertices. -/
def faceMap (n j : ℕ) : Fin (n + 1) → Fin (n + 2) := fun k =>
  ⟨if k.1 < j then k else k + 1, by split <;> omega⟩

/-- The map of vertices `0, …, i, n, …, i`.  These are the simplices of the prism between a simplex
and the reversed simplex. -/
def foldMap (n i : ℕ) : Fin (n + 2) → Fin (n + 1) := fun k =>
  ⟨if k.1 ≤ i then min k n else n + i + 1 - k, by split <;> omega⟩

/-- The identity behind the homotopy, for a function `F` of maps between the vertices of a simplex:
the sum over the faces of the prism whose ends are the simplex and the reversed simplex. -/
theorem sum_reversal {G : Type*} [AddCommGroup G] (m : ℕ) (F : (Fin (m + 2) → Fin (m + 2)) → G) :
    ∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1),
        ((-1) ^ (j + i) * reversalSign (m - i)) • F (faceMap m j ∘ foldMap m i) +
      ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3),
        ((-1) ^ (i + j) * reversalSign (m + 1 - i)) • F (foldMap (m + 1) i ∘ faceMap (m + 1) j) =
      reversalSign (m + 1) • F Fin.rev - F id := by
  have hpow {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
    rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]
  have hcancel {f g : Fin (m + 2) → Fin (m + 2)} (hfg : f = g) {c d : ℤ} (h : c + d = 0) :
      c • F f + d • F g = 0 := by
    rw [hfg, ← add_zsmul, h, zero_zsmul]
  refine (sum_add_sum_eq m _ _ (fun i j hj hi => hcancel ?_ ?_) (fun i j hij hj => hcancel ?_ ?_)
    fun i hi => hcancel ?_ ?_).trans ?_
  · funext k
    simp only [Function.comp_apply, faceMap, foldMap, Fin.ext_iff]
    split_ifs <;> omega
  · rw [show m + 1 - (i + 1) = m - i by omega, ← add_mul, show i + 1 + j = j + i + 1 by omega,
      pow_succ]
    ring
  · funext k
    simp only [Function.comp_apply, faceMap, foldMap, Fin.ext_iff]
    split_ifs <;> omega
  · rw [show m + 1 - i = m - i + 1 by omega, reversalSign_succ, mul_comm (reversalSign _),
      ← mul_assoc, ← pow_add, ← add_mul,
      hpow (show (i + j + (m - i + 1)) % 2 = (m + i + 2 - j + i + 1) % 2 by omega), pow_succ]
    ring
  · funext k
    simp only [Function.comp_apply, faceMap, foldMap, Fin.ext_iff]
    split_ifs <;> omega
  · rw [show m + 1 - (i + 1) = m - i by omega, show m + 1 - i = m - i + 1 by omega,
      reversalSign_succ, mul_comm (reversalSign _) ((-1) ^ _), ← mul_assoc, ← pow_add, ← add_mul,
      hpow (show (i + 1 + (i + 1)) % 2 = 0 % 2 by omega),
      hpow (show (i + (m + 2) + (m - i + 1)) % 2 = 1 % 2 by omega)]
    ring
  · rw [hpow (show (m + 1 + (m + 2)) % 2 = 1 % 2 by omega), Nat.sub_self, Nat.sub_zero,
      sub_eq_add_neg]
    have h0 : foldMap (m + 1) 0 ∘ faceMap (m + 1) 0 = Fin.rev := by
      funext k
      simp only [Function.comp_apply, faceMap, foldMap, Fin.ext_iff, Fin.val_rev]
      split_ifs <;> omega
    have h1 : foldMap (m + 1) (m + 1) ∘ faceMap (m + 1) (m + 2) = id := by
      funext k
      simp only [Function.comp_apply, faceMap, foldMap, Fin.ext_iff, id]
      split_ifs <;> omega
    simp [h0, h1, reversalSign]

end Published2.LocalCoefficients
