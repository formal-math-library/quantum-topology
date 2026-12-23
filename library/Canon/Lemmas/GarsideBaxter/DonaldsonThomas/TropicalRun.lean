import Canon.Cluster.DonaldsonThomas
import Canon.Lemmas.Cluster.ExchangeType

/-!
# Runs of tropical mutations

A run can be split, run backwards and changed in all signs.  On the non-negative combinations of
points whose runs meet every mutation with one sign it is linear.

## Main statements

* `GarsideBaxter.DonaldsonThomas.tropicalXRun_append`, `tropicalXRun_reverse`,
  `tropicalXRun_neg`: the three operations.
* `GarsideBaxter.DonaldsonThomas.tropicalXMutation_sum`: linearity of one mutation.
-/

open Cluster Matrix

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [DecidableEq I] {ε : Matrix I I ℤ}

/-- The run along a concatenation. -/
theorem tropicalXRun_append (ε : Matrix I I ℤ) (ks ls : List I) (x : I → ℤ) :
    tropicalXRun ε (ks ++ ls) x =
      tropicalXRun (ks.foldl (matrixMutation id) ε) ls (tropicalXRun ε ks x) := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih => simp [tropicalXRun, ih]

/-- A mutation is the coordinate change of a shear: the coefficient at `i` is the positive part of
the entry signed as the coordinate at the mutated index. -/
theorem tropicalXMutation_eq (ε : Matrix I I ℤ) (k : I) (x : I → ℤ) {i : I} (hi : i ≠ k) {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hsx : 0 ≤ s * x k) :
    tropicalXMutation ε k x i = x i + max (s * ε i k) 0 * x k := by
  simp only [tropicalXMutation, hi, if_false]
  rcases lt_trichotomy (ε i k) 0 with he | he | he
  · rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, Left.nonneg_neg_iff] at hsx ⊢
    · simp [Int.sign_eq_neg_one_of_neg he, he.le, hsx]
    · simp [Int.sign_eq_neg_one_of_neg he, he.le, hsx]; ring
  · simp [he]
  · rcases hs with rfl | rfl <;> simp only [one_mul, neg_mul, Left.nonneg_neg_iff] at hsx ⊢
    · simp [Int.sign_eq_one_of_pos he, he.le, hsx]
    · simp [Int.sign_eq_one_of_pos he, he.le, hsx]

/-- The mutation at the same index in the mutated seed undoes a mutation. -/
theorem tropicalXMutation_mutation (ε : Matrix I I ℤ) (k : I) (x : I → ℤ) :
    tropicalXMutation (matrixMutation id ε k) k (tropicalXMutation ε k x) = x := by
  funext i
  by_cases hi : i = k
  · simp [tropicalXMutation, hi]
  · obtain ⟨s, hs, hsx⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * x k :=
      (le_total 0 (x k)).elim (fun h => ⟨1, .inl rfl, by simpa using h⟩)
        fun h => ⟨-1, .inr rfl, by simpa using h⟩
    rw [tropicalXMutation_eq _ k _ hi (s := -s) (by omega) (by simpa [tropicalXMutation] using hsx),
      tropicalXMutation_eq ε k x hi hs hsx, matrixMutation_of_eq id ε k i k (.inr rfl)]
    simp [tropicalXMutation]

/-- The mutations of a run made backwards undo it. -/
theorem foldl_matrixMutation_reverse (ε : Matrix I I ℤ) (ks : List I) :
    ks.reverse.foldl (matrixMutation id) (ks.foldl (matrixMutation id) ε) = ε := by
  induction ks generalizing ε with
  | nil => rfl
  | cons k ks ih => simp [ih, matrixMutation_matrixMutation]

/-- A run keeps skew symmetry. -/
theorem foldl_matrixMutation_skew (ks : List I) :
    ∀ {ε : Matrix I I ℤ}, (∀ i j, ε i j = -ε j i) →
      ∀ i j, ks.foldl (matrixMutation id) ε i j = -ks.foldl (matrixMutation id) ε j i := by
  induction ks with
  | nil => exact fun h => h
  | cons k ks ih => exact fun h => ih fun i j => matrixMutation_apply_eq_neg _ h k i j

/-- The mutations of a run made backwards undo it on tropical points. -/
theorem tropicalXRun_reverse (ε : Matrix I I ℤ) (ks : List I) (x : I → ℤ) :
    tropicalXRun (ks.foldl (matrixMutation id) ε) ks.reverse (tropicalXRun ε ks x) = x := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih =>
    rw [List.reverse_cons, List.foldl_cons, tropicalXRun, tropicalXRun_append, ih,
      foldl_matrixMutation_reverse]
    exact tropicalXMutation_mutation ε k x

/-- The mutation of the opposite matrix is the opposite of the mutated one. -/
theorem matrixMutation_opposite (ε : Matrix I I ℤ) (k : I) :
    matrixMutation id (-ε) k = -matrixMutation id ε k := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp [matrixMutation_of_eq id _ k i j h]
  · rw [not_or] at h
    simp only [Matrix.neg_apply, matrixMutation_of_ne id _ k i j h.1 h.2, id, neg_neg]
    linear_combination ε k j * max_zero_sub_max_neg_zero (ε i k) -
      ε i k * max_zero_sub_max_neg_zero (ε k j)

/-- The run of opposite matrices. -/
theorem foldl_matrixMutation_neg (ε : Matrix I I ℤ) (ks : List I) :
    ks.foldl (matrixMutation id) (-ε) = -ks.foldl (matrixMutation id) ε := by
  induction ks generalizing ε with
  | nil => rfl
  | cons k ks ih => simp [matrixMutation_opposite, ih]

/-- The opposite points run in the opposite seeds to the opposite points. -/
theorem tropicalXRun_neg (ε : Matrix I I ℤ) (ks : List I) (x : I → ℤ) :
    tropicalXRun (-ε) ks (-x) = -tropicalXRun ε ks x := by
  induction ks generalizing ε x with
  | nil => rfl
  | cons k ks ih =>
    rw [tropicalXRun, tropicalXRun, matrixMutation_opposite, ← ih]
    congr 1
    funext i
    by_cases hi : i = k <;> simp [tropicalXMutation, hi, Int.sign_neg]
    ring

/-- A mutation is linear on points that have one sign at the mutated index. -/
theorem tropicalXMutation_sum {ι : Type*} [Fintype ι] (ε : Matrix I I ℤ) (k : I)
    (p : ι → ℤ) (hp : ∀ l, 0 ≤ p l) (x : ι → I → ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hsx : ∀ l, 0 ≤ s * x l k) :
    tropicalXMutation ε k (∑ l, p l • x l) = ∑ l, p l • tropicalXMutation ε k (x l) := by
  funext i
  by_cases hi : i = k
  · simp [tropicalXMutation, hi, Finset.sum_apply]
  · have h : 0 ≤ s * (∑ l, p l • x l) k := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_nonneg fun l _ => by
        rw [mul_left_comm]; exact mul_nonneg (hp l) (hsx l)
    rw [tropicalXMutation_eq ε k _ hi hs h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by
      rw [tropicalXMutation_eq ε k (x l) hi hs (hsx l)]; ring

end GarsideBaxter.DonaldsonThomas
