/-
The jump matrix of a grid diagram whose rows carry colours.
-/
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.RingTheory.AdjugateOrder

/-!
# The coloured jump matrix of a grid diagram

Let the rows of a planar grid diagram `G` carry colours `u j`, units of a commutative ring, the
rows of the `X` and of the `O` of every column having the same colour: the colours are constant
along the components of the link.  The strands of the braid of `G` are the rows met by a
vertical line between two columns; the weight of a point of the line is the product of the
colours of the rows met below it.  The determinant of the matrix of the weights of all points
of the grid is the product of the `u j - 1` over all rows but the last, times a minor of the
coloured jump matrix, whose row `i` is the change across the column `i` of the vector of the
weights of the strands.

## Main definitions

* `Grid.Diagram.colouredWeight G u c j`: the product of the colours of the rows met before the
  column `c` below the row `j`.
* `Grid.Diagram.colouredStrandVec G u c`: the weights of the strands met before the column `c`.
* `Grid.Diagram.colouredJumpMatrix G u`: the coloured jump matrix.

## Main statements

* `Grid.Diagram.colouredJumpMatrix_mulVec_sub_one`: the coloured jump matrix kills the vector
  of the `u j - 1`.
* `Grid.Diagram.det_colouredWeight`: the determinant of the matrix of the weights.
* `Grid.Diagram.det_submatrix_colouredJumpMatrix_O`: the minor of the coloured jump matrix
  without its last row and the column of the last `O`.
-/

namespace Finset

variable {R : Type*} [CommRing R]

/-- A telescoping sum: the sum over the elements `j` of a finite linearly ordered set of the
product of the `f r` over the elements `r < j`, times `f j - 1`, is the product of all the
`f r`, minus one. -/
theorem sum_prod_filter_lt_mul_sub_one {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → R) :
    ∑ j ∈ s, (∏ r ∈ s.filter (· < j), f r) * (f j - 1) = ∏ r ∈ s, f r - 1 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : (insert a s).filter (· < a) = s := by
      ext r
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd h' (lt_irrefl _)
        · exact h
      · exact fun h => ⟨Or.inr h, ha r h⟩
    have h2 : ∀ j ∈ s, (insert a s).filter (· < j) = s.filter (· < j) := by
      intro j hj
      ext r
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd (h'.trans (ha j hj)) (lt_irrefl _)
        · exact ⟨h, h'⟩
      · exact fun h => ⟨Or.inr h.1, h.2⟩
    rw [sum_insert hna, h1, prod_insert hna,
      sum_congr rfl fun j hj => by rw [h2 j hj], ih]
    ring

end Finset

namespace Grid

namespace Diagram

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The weight of the point of the row `j` on the vertical line before the column `c`, for
colours `u` of the rows: the product of the colours of the rows below `j` that are met before
the column `c`. -/
def colouredWeight (G : Diagram n) (u : Fin n → Rˣ) (c : ℕ) (j : Fin n) : Rˣ :=
  ∏ r ∈ (G.rowsBefore c).filter (· < j), u r

/-- The vector of the weights of the strands met before the column `c`: its entry in a row that
is met is the weight of that row, the product of the colours of the strands below, and its
entry in a row that is not met is `0`. -/
def colouredStrandVec (G : Diagram n) (u : Fin n → Rˣ) (c : ℕ) (j : Fin n) : R :=
  if j ∈ G.rowsBefore c then (G.colouredWeight u c j : R) else 0

/-- The coloured jump matrix of a grid diagram: its row `i` is the change of the vector of the
weights of the strands across the column `i`. -/
def colouredJumpMatrix (G : Diagram n) (u : Fin n → Rˣ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => G.colouredStrandVec u (i + 1) j - G.colouredStrandVec u i j

/-- The weight as a product in the ring. -/
theorem colouredWeight_val (G : Diagram n) (u : Fin n → Rˣ) (c : ℕ) (j : Fin n) :
    (G.colouredWeight u c j : R) = ∏ r ∈ (G.rowsBefore c).filter (· < j), (u r : R) := by
  rw [colouredWeight, Units.coe_prod]

/-- No row lies below the lowest row: its weight is `1`. -/
theorem colouredWeight_zero {k : ℕ} (G : Diagram (k + 1)) (u : Fin (k + 1) → Rˣ) (c : ℕ) :
    G.colouredWeight u c 0 = 1 := by
  rw [colouredWeight, Finset.filter_false_of_mem, Finset.prod_empty]
  exact fun j _ => Fin.not_lt_zero j

/-- From one row to the next the weight is multiplied by the colour of the row if it is met. -/
theorem colouredWeight_succ_row (G : Diagram n) (u : Fin n → Rˣ) (c : ℕ) (j : Fin n)
    (hj : (j : ℕ) + 1 < n) :
    G.colouredWeight u c ⟨j + 1, hj⟩ =
      G.colouredWeight u c j * if j ∈ G.rowsBefore c then u j else 1 := by
  unfold colouredWeight
  split_ifs with hm
  · have h : (G.rowsBefore c).filter (· < (⟨j + 1, hj⟩ : Fin n)) =
        insert j ((G.rowsBefore c).filter (· < j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
        · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl h3
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨(Fin.ext h : r = j) ▸ hm, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [h, Finset.prod_insert (by simp), mul_comm]
  · have h : (G.rowsBefore c).filter (· < (⟨j + 1, hj⟩ : Fin n)) =
        (G.rowsBefore c).filter (· < j) := by
      ext r
      simp only [Finset.mem_filter, Fin.lt_def]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, lt_of_le_of_ne (by omega) fun h3 => hm ?_⟩
        exact (Fin.ext h3 : r = j) ▸ h1
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by omega⟩
    rw [h, mul_one]

/-- From one row to the next the weight grows by `u j - 1` times the entry of the vector of the
strands. -/
theorem colouredWeight_succ {k : ℕ} (G : Diagram (k + 1)) (u : Fin (k + 1) → Rˣ) (c : ℕ)
    (j : Fin k) :
    (G.colouredWeight u c j.succ : R) =
      ((u j.castSucc : R) - 1) * G.colouredStrandVec u c j.castSucc +
        (G.colouredWeight u c j.castSucc : R) := by
  have h := G.colouredWeight_succ_row u c j.castSucc (by simp)
  have e : (⟨(j.castSucc : ℕ) + 1, by simp⟩ : Fin (k + 1)) = j.succ := Fin.ext (by simp)
  rw [e] at h
  rw [h, colouredStrandVec]
  split_ifs with hm
  · rw [Units.val_mul]
    ring
  · rw [mul_one, mul_zero, zero_add]

/-- **The determinant of the matrix of the weights.**  The matrix of the weights of all points
of the grid, for all vertical lines and all rows: its determinant is the product of the
`u j - 1` over all rows `j` but the last, times the determinant of the coloured jump matrix
without its last row and its last column. -/
theorem det_colouredWeight {k : ℕ} (G : Diagram (k + 1)) (u : Fin (k + 1) → Rˣ) :
    (Matrix.of fun i j : Fin (k + 1) => (G.colouredWeight u i j : R)).det =
      (∏ j : Fin k, ((u j.castSucc : R) - 1)) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc Fin.castSucc).det := by
  -- the matrix with first column `1` and the vectors of the strands in the other columns
  set Y : Matrix (Fin (k + 1)) (Fin (k + 1)) R := Matrix.of fun i j =>
    Fin.cases (1 : R) (fun j' : Fin k => G.colouredStrandVec u i j'.castSucc) j with hY
  have h1 : (Matrix.of fun i j : Fin (k + 1) => (G.colouredWeight u i j : R)).det =
      (Matrix.of fun i j : Fin (k + 1) =>
        (Fin.cases (1 : R) (fun j' : Fin k => (u j'.castSucc : R) - 1) j : R) * Y i j).det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) (fun i => ?_)
      (fun i j => ?_)
    · simp only [Matrix.of_apply, hY, Fin.cases_zero, mul_one, G.colouredWeight_zero,
        Units.val_one]
    · simp only [Matrix.of_apply, hY, Fin.cases_succ, one_mul]
      exact G.colouredWeight_succ u i j
  have h2 : Y.det = (Matrix.of fun i j : Fin (k + 1) =>
      (Fin.cases (Y 0 j) (fun i' : Fin k => Y i'.succ j - Y i'.castSucc j) i : R)).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => ?_)
      (fun i j => ?_)
    · simp only [Matrix.of_apply, Fin.cases_zero]
    · simp only [Matrix.of_apply, Fin.cases_succ, one_mul, sub_add_cancel]
  rw [h1, Matrix.det_mul_row, Fin.prod_univ_succ, h2, Matrix.det_succ_column_zero,
    Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, one_mul, Matrix.of_apply, Fin.val_zero, pow_zero,
    hY, sub_self, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rfl

/-- The weights of the strands met before a column, each times its colour minus one, add up to
the product of the colours of these strands minus one. -/
theorem sum_colouredStrandVec_mul_sub_one (G : Diagram n) (u : Fin n → Rˣ) (c : ℕ) :
    ∑ j, G.colouredStrandVec u c j * ((u j : R) - 1) =
      ∏ r ∈ G.rowsBefore c, (u r : R) - 1 := by
  rw [← Finset.sum_prod_filter_lt_mul_sub_one (G.rowsBefore c) fun r => (u r : R),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ G.rowsBefore c)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j => ¬ j ∈ G.rowsBefore c),
      G.colouredStrandVec u c j * ((u j : R) - 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [colouredStrandVec, if_neg (Finset.mem_filter.1 hj).2, zero_mul]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [colouredStrandVec, if_pos hj, colouredWeight_val]

/-- The product of the colours of the strands does not change across a column, when the rows of
the `X` and of the `O` of the column have the same colour. -/
theorem prod_rowsBefore_succ (G : Diagram n) {u : Fin n → Rˣ}
    (hu : ∀ i, u (G.X i) = u (G.O i)) (i : Fin n) :
    ∏ r ∈ G.rowsBefore (i + 1), (u r : R) = ∏ r ∈ G.rowsBefore i, (u r : R) := by
  have hO : G.O i ∉ (G.rowsBefore i).erase (G.X i) := fun h =>
    G.O_notMem_rowsBefore i (Finset.mem_of_mem_erase h)
  rw [G.rowsBefore_succ, Finset.prod_insert hO, ← hu,
    Finset.mul_prod_erase _ (fun r => (u r : R)) (G.X_mem_rowsBefore i)]

/-- **The coloured jump matrix kills the vector of the colours minus one**, when the rows of
the `X` and of the `O` of every column have the same colour. -/
theorem colouredJumpMatrix_mulVec_sub_one (G : Diagram n) {u : Fin n → Rˣ}
    (hu : ∀ i, u (G.X i) = u (G.O i)) :
    (G.colouredJumpMatrix u).mulVec (fun j => (u j : R) - 1) = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, colouredJumpMatrix, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib, Pi.zero_apply]
  rw [G.sum_colouredStrandVec_mul_sub_one, G.sum_colouredStrandVec_mul_sub_one,
    G.prod_rowsBefore_succ hu, sub_self]

/-- **The minor without the column of the last `O`.**  The minor of the coloured jump matrix
without its last row and the column of the last `O`, times the colour of the last row minus
one, is the sign of the permutation `G.O` times the minor without its last row and its last
column, times the colour of the row of the last `O` minus one. -/
theorem det_submatrix_colouredJumpMatrix_O {k : ℕ} (G : Diagram (k + 1))
    {u : Fin (k + 1) → Rˣ} (hu : ∀ i, u (G.X i) = u (G.O i)) :
    ((u (Fin.last k) : R) - 1) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det =
      ((Equiv.Perm.sign G.O : ℤˣ) : ℤ) • (((u (G.O (Fin.last k)) : R) - 1) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc Fin.castSucc).det) := by
  have h1 : ∀ A : Matrix (Fin (k + 1)) (Fin (k + 1)) R,
      (A.submatrix Fin.castSucc Fin.castSucc).det =
        (A.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).det := by
    intro A
    rw [← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    simp
  have h2 : ((G.colouredJumpMatrix u).submatrix id G.O).updateRow (Fin.last k)
      (Pi.single (Fin.last k) 1) =
      ((G.colouredJumpMatrix u).updateRow (Fin.last k)
        (Pi.single (G.O (Fin.last k)) 1)).submatrix id G.O := by
    ext a i
    by_cases ha : a = Fin.last k
    · subst ha
      simp [Matrix.updateRow_self, Pi.single_apply, G.O.injective.eq_iff]
    · simp [Matrix.updateRow_ne ha]
  have h3 : ((G.colouredJumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)) =
      ((G.colouredJumpMatrix u).submatrix id G.O).submatrix Fin.castSucc Fin.castSucc := rfl
  have h4 := Matrix.adjugate_mul_eq_adjugate_mul_of_mulVec_eq_zero (G.colouredJumpMatrix u)
    (fun j => (u j : R) - 1) (G.colouredJumpMatrix_mulVec_sub_one hu) (Fin.last k)
    (G.O (Fin.last k)) (Fin.last k)
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, mul_comm _ ((u (G.O (Fin.last k)) : R) - 1)]
    at h4
  rw [h3, h1, h2, Matrix.det_permute', h1, mul_comm, mul_assoc, h4]
  rcases Int.units_eq_one_or (Equiv.Perm.sign G.O) with h | h <;> simp [h]

end Diagram

end Grid
