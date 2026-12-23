/-
Common positive eigenvectors of non-negative matrices with a connected graph.
-/
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

/-!
# Uniqueness of the Perron–Frobenius vector

Let `S` be a set of real matrices on a finite set, with entries `≥ 0` off the diagonal, such that
every index is joined to every other by a path of entries different from zero.  Two common
eigenvectors of `S` with positive entries are proportional
(`Matrix.exists_eq_smul_of_common_eigenvector`).
-/

namespace Matrix

variable {n : Type*} [Fintype n] {A : Matrix n n ℝ} {v w : n → ℝ} {a b c : ℝ} {i : n}

/-- The row of an index `i` with `v i = c * w i`, for two eigenvectors `v` and `w`. -/
private theorem sum_mul_sub_eq (hv : A *ᵥ v = a • v) (hw : A *ᵥ w = b • w)
    (hi : v i = c * w i) : ∑ j, A i j * (v j - c * w j) = (a - b) * v i := by
  have h1 : ∑ j, A i j * v j = a * v i := congrFun hv i
  have h2 : ∑ j, A i j * w j = b * w i := congrFun hw i
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ c, ← Finset.mul_sum, h1, h2]
  linear_combination b * hi

omit [Fintype n] in
/-- The terms of the row of an index `i` with `v i = c * w i` are not negative if `c * w ≤ v`. -/
private theorem mul_sub_nonneg (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hle : ∀ j, c * w j ≤ v j)
    (hi : v i = c * w i) (j : n) : 0 ≤ A i j * (v j - c * w j) := by
  by_cases hij : i = j
  · rw [← hij, hi, sub_self, mul_zero]
  · exact mul_nonneg (hA i j hij) (sub_nonneg.2 (hle j))

/-- If `c * w ≤ v`, with equality at an index, the eigenvalue of `v` is at least that of `w`. -/
private theorem le_of_mulVec_eq_smul (hA : ∀ i j, i ≠ j → 0 ≤ A i j) (hv : A *ᵥ v = a • v)
    (hw : A *ᵥ w = b • w) (hle : ∀ j, c * w j ≤ v j) (hi : v i = c * w i) (hvi : 0 < v i) :
    b ≤ a :=
  sub_nonneg.1 (nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun j _ => mul_sub_nonneg hA hle hi j).trans_eq (sum_mul_sub_eq hv hw hi))
    hvi)

/-- The least quotient of the entries of two vectors. -/
private theorem exists_min_ratio [Nonempty n] (v : n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ c : ℝ, (∀ j, c * w j ≤ v j) ∧ ∃ i, v i = c * w i := by
  obtain ⟨i, hi⟩ := Finite.exists_min fun i => v i / w i
  exact ⟨v i / w i, fun j => (le_div_iff₀ (hw j)).1 (hi j), i, (div_mul_cancel₀ _ (hw i).ne').symm⟩

/-- **Uniqueness of the Perron–Frobenius vector.**  Let `S` be a set of matrices with entries
`≥ 0` off the diagonal, whose entries different from zero join every index to every other.  Two
common eigenvectors of `S` with positive entries are proportional. -/
theorem exists_eq_smul_of_common_eigenvector {S : Set (Matrix n n ℝ)}
    (hS : ∀ A ∈ S, ∀ i j, i ≠ j → 0 ≤ A i j)
    (hc : ∀ i j, Relation.ReflTransGen (fun i j => ∃ A ∈ S, A i j ≠ 0) i j)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hSv : ∀ A ∈ S, ∃ a : ℝ, A *ᵥ v = a • v)
    (hSw : ∀ A ∈ S, ∃ b : ℝ, A *ᵥ w = b • w) : ∃ c : ℝ, v = c • w := by
  cases isEmpty_or_nonempty n
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨c, hle, i, hi⟩ := exists_min_ratio v hw
  obtain ⟨c', hle', i', hi'⟩ := exists_min_ratio w hv
  refine ⟨c, funext fun j => ?_⟩
  induction hc i j with
  | refl => exact hi
  | @tail j k _ hjk ih =>
    obtain ⟨A, hA, hjk⟩ := hjk
    obtain ⟨a, ha⟩ := hSv A hA
    obtain ⟨b, hb⟩ := hSw A hA
    have hab : a = b := le_antisymm (le_of_mulVec_eq_smul (hS A hA) hb ha hle' hi' (hw i'))
      (le_of_mulVec_eq_smul (hS A hA) ha hb hle hi (hv i))
    have h := sum_mul_sub_eq ha hb ih
    rw [hab, sub_self, zero_mul] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_sub_nonneg (hS A hA) hle ih j).1 h k (Finset.mem_univ k))).resolve_left hjk)

end Matrix
