import Canon.Cluster.CoordinateSequence
import Canon.Lemmas.Cluster.MutationFinite.KernelRows

/-!
# Mutation of matrices stored as lists of rows

The classification of the skew-symmetric matrices of finite mutation class computes mutations with
integer matrices stored as lists of rows. The rows that these computations give are those of the
official mutation `Cluster.matrixMutation` and, for a sequence of mutations, of the official matrix
`Cluster.mutatedExchange`, whose entries are rational numbers.

## Main results

* `Published3.Links.RowMutation.addMutation_agreement`: one entry.
* `Published3.Links.RowMutation.mutRow_agreement`: one row.
* `Published3.Links.RowMutation.mutateRowsList_agreement`,
  `Published3.Links.RowMutation.mutRowsList_agreement`: a sequence of mutations.
-/

namespace Published3.Links.RowMutation

open Cluster Cluster.Quiv

variable {m : Type*} [DecidableEq m] {n : ℕ}

/-- **The change of one entry.** Outside the row and the column of the mutated index the mutation
changes the entries of an exchange matrix by the rule `Cluster.Quiv.addMutation`. -/
theorem addMutation_agreement {l : Type*} [DecidableEq l] (f : l → m) (B : Matrix m l ℤ) (k : l)
    {i : m} {j : l} (hi : i ≠ f k) (hj : j ≠ k) :
    addMutation (B i j) (B i k) (B (f k) j) = matrixMutation f B k i j := by
  simp [matrixMutation, addMutation_eq, absInt, hi, hj]

/-- **The change of one row.** A row of the mutated matrix other than that of the mutated index is
computed by `Cluster.Quiv.mutRow` from the same row and the row of the index. -/
theorem mutRow_agreement (f : Fin n → m) (B : Matrix m (Fin n) ℤ) (k : Fin n) {i : m}
    (hi : i ≠ f k) : mutRow k (B i k) (List.ofFn (B i)) 0 (List.ofFn (B (f k))) =
      List.ofFn (matrixMutation f B k i) := by
  obtain ⟨hl, hv⟩ := mutRow_spec k (B i k) (List.ofFn (B i)) 0 (List.ofFn (B (f k))) (by simp)
  refine List.ext_getElem (by simp [hl]) fun j h₁ h₂ => ?_
  have := hv j (by simpa using h₂)
  have hj : j < n := by simpa using h₂
  rw [List.getD_eq_getElem _ _ h₁] at this
  rw [this]
  simp [matrixMutation, absInt, hi, hj, Fin.ext_iff]

/-- The rows of a square matrix of integers. -/
def rows (B : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (B i)

/-- The entries of the rows of a matrix. -/
theorem entryAt_rows (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    entryAt (rows B) i j = B i j := by
  simp [entryAt, rows]

/-- The rows of a matrix form a square. -/
theorem isSquareRows_rows (B : Matrix (Fin n) (Fin n) ℤ) : IsSquareRows n (rows B) :=
  ⟨by simp [rows], fun r hr => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hr
    simp⟩

/-- One mutation of the rows of a matrix gives the rows of the mutated matrix. -/
theorem mutateRows_rows (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    mutateRows n (rows B) k = rows (matrixMutation id B k) := by
  refine (isSquareRows_tabulate n _).ext (isSquareRows_rows _) fun i hi j hj => ?_
  refine (congrFun₂ (ofRows_mutateRows n (rows B) k) ⟨i, hi⟩ ⟨j, hj⟩).trans ?_
  rw [show ofRows n (rows B) = B from funext₂ (entryAt_rows B)]
  exact (entryAt_rows _ ⟨i, hi⟩ ⟨j, hj⟩).symm

/-- One mutation of an integer matrix, read in the rational numbers. -/
theorem mutateExchange_intCast {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k : I) :
    CoordinateSeed.mutateExchange (fun i j => (B i j : ℚ)) k =
      fun i j => (matrixMutation id B k i j : ℚ) := by
  have key (a b : ℤ) : (|a| * b + a * |b|) / 2 = if 0 < a * b then |a| * b else 0 := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      have := mul_nonneg ha hb
      split_ifs <;> omega
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, if_neg (mul_nonpos_of_nonneg_of_nonpos ha hb).not_gt]
      simp
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, if_neg (mul_nonpos_of_nonpos_of_nonneg ha hb).not_gt]
      simp
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, mul_neg, neg_mul]
      have := mul_nonneg_of_nonpos_of_nonpos ha hb
      split_ifs <;> omega
  funext i j
  by_cases h : i = k ∨ j = k
  · simp [CoordinateSeed.mutateExchange, matrixMutation, h]
  · simp only [CoordinateSeed.mutateExchange, matrixMutation, Matrix.of_apply, id, h, if_false, key]
    by_cases h' : 0 < B i k * B k j
    · rw [if_pos h', if_pos (by exact_mod_cast h')]
      push_cast
      rfl
    · rw [if_neg h', if_neg (by exact_mod_cast h'), add_zero]

/-- **A sequence of mutations.** The rows computed by `Cluster.Quiv.mutateRowsList` from those of an
integer matrix are the rows of the exchange matrix after the mutations. -/
theorem mutateRowsList_agreement (B : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) :
    (mutateRowsList n (rows B) (ks.map (↑))).map (List.map ((↑) : ℤ → ℚ)) =
      List.ofFn fun i => List.ofFn (mutatedExchange (fun i j => (B i j : ℚ)) ks i) := by
  induction ks generalizing B with
  | nil => simp [mutateRowsList, mutatedExchange, rows, List.map_ofFn, Function.comp_def]
  | cons k ks ih =>
    rw [mutatedExchange, List.foldl_cons, mutateExchange_intCast]
    refine Eq.trans ?_ (ih (matrixMutation id B k))
    rw [← mutateRows_rows]
    rfl

/-- The same for the computation by `Cluster.Quiv.mutRowsList`, which evaluates the rows after each
mutation. -/
theorem mutRowsList_agreement (B : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) :
    (mutRowsList (ks.map (↑)) (rows B)).map (List.map ((↑) : ℤ → ℚ)) =
      List.ofFn fun i => List.ofFn (mutatedExchange (fun i j => (B i j : ℚ)) ks i) := by
  rw [mutRowsList_eq_mutateRowsList (isSquareRows_rows B) _ (by simp), mutateRowsList_agreement]

end Published3.Links.RowMutation
