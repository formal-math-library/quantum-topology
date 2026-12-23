import Canon.Lemmas.Cluster.FiniteType.ColumnFrame
import Canon.Published.Cluster.CVectorMutation

/-!
# The mutation of c-vectors

`Cluster.columnMutation` mutates a family of integer vectors, and
`Published.Cluster.mutateCVectors` mutates the integer matrix with these vectors as rows; the
exchange matrix of the second is the transpose of that of the first. The first reads the sign of the
mutated vector from the whole vector, the second entry by entry. For c-vectors, whose entries have a
common sign, the two mutations agree.

## Main results

* `Published.Links.CVectorMutation.mutateCVectors_eq`: the agreement when the entries of the mutated
  vector have a common sign.
* `Published.Links.CVectorMutation.mutateCVectors_eq_iff`: all the cases in which the two mutations
  agree.
-/

open Matrix

namespace Published.Links.CVectorMutation

variable {ι : Type*}

/-- A vector whose entries have a common sign gets the same sign entry by entry and as a whole. -/
theorem max_sign_mul_mul {v : ι → ℤ} (h : 0 ≤ v ∨ v ≤ 0) (b : ℤ) (i : ι) :
    max ((v i).sign * b) 0 * v i = max (Cluster.columnSign v * b) 0 * v i := by
  rcases eq_or_ne (v i) 0 with h0 | h0
  · simp [h0]
  have hv : v ≠ 0 := fun e => h0 (congrFun e i)
  rcases h with h | h
  · rw [Int.sign_eq_one_of_pos (lt_of_le_of_ne (h i) h0.symm), Cluster.columnSign, if_pos ⟨h, hv⟩]
  · have hi : v i < 0 := lt_of_le_of_ne (h i) h0
    rw [Int.sign_eq_neg_one_of_neg hi, Cluster.columnSign, if_neg fun e => hi.not_ge (e.1 i)]

variable [DecidableEq ι] (B : Matrix ι ι ℤ) (C : ι → ι → ℤ) (k : ι)

/-- **The mutations of c-vectors agree.** Suppose that the entries of the vector `C k` have a common
sign, as is the case for c-vectors. Then `Published.Cluster.mutateCVectors` takes the matrix with
the rows `C j` to the matrix with the rows given by `Cluster.columnMutation`. -/
theorem mutateCVectors_eq (h : 0 ≤ C k ∨ C k ≤ 0) :
    Published.Cluster.mutateCVectors Bᵀ (of C) k = of (Cluster.columnMutation B k C) := by
  ext j i
  simp only [Published.Cluster.mutateCVectors, Cluster.columnMutation, of_apply, transpose_apply]
  split_ifs with hj
  · rfl
  · rw [max_sign_mul_mul h]
    rfl

/-- The mutations `Published.Cluster.mutateCVectors` and `Cluster.columnMutation` agree exactly when
the entries of the vector `C k` have a common sign or when the mutation at `k` changes no other
vector. -/
theorem mutateCVectors_eq_iff :
    Published.Cluster.mutateCVectors Bᵀ (of C) k = of (Cluster.columnMutation B k C) ↔
      (0 ≤ C k ∨ C k ≤ 0) ∨ ∀ j ≠ k, B k j = 0 := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hk j hj => ?_, ?_⟩
  · obtain ⟨hk1, hk2⟩ := not_or.1 hk
    obtain ⟨i, hi⟩ : ∃ i, 0 < C k i := by simpa [Pi.le_def] using hk2
    have hs : Cluster.columnSign (C k) = -1 := if_neg fun e => hk1 e.1
    have e := congrFun₂ h j i
    simp only [Published.Cluster.mutateCVectors, Cluster.columnMutation, of_apply, transpose_apply,
      if_neg hj, Int.sign_eq_one_of_pos hi, hs, one_mul, neg_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_right_inj, mul_left_inj' hi.ne'] at e
    omega
  · rintro (h | h)
    · exact mutateCVectors_eq B C k h
    · ext j i
      simp only [Published.Cluster.mutateCVectors, Cluster.columnMutation, of_apply,
        transpose_apply]
      split_ifs with hj
      · rfl
      · simp [h j hj]

end Published.Links.CVectorMutation
