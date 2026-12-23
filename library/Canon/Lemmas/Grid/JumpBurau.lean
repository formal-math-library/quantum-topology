/-
The jump matrix of a grid diagram and the Burau matrix of its braid.
-/
import Canon.Lemmas.Burau.Jump
import Canon.Lemmas.Grid.BraidWordExponent
import Canon.Lemmas.Grid.RankBefore
import Canon.Lemmas.Matrix.RankOneUpdates

/-!
# The jump matrix of a grid diagram and the Burau matrix of its braid

Let `G` be a grid diagram of grid number `k + 1` and `u` a unit of a commutative ring.  The
minor of the jump matrix of `G` (`Grid.Diagram.jumpMatrix`) without its last row and its last
column is, up to the sign of the permutation `G.O` and powers of `u`, the Alexander determinant
of the Burau matrix of the braid of `G` with parameters `u` and `1`
(`Grid.Diagram.det_submatrix_jumpMatrix`).

The proof labels the strands of the braid by the rows of the diagram.  Across the column `i`
only the label of the strand that jumps changes, and the new label in the row of the `O` is a
combination of the old labels whose coefficients are read off the row `i` of the jump matrix
(`Grid.Diagram.strandIncl_mulVec_timeMat_mulVec`).  The braid thus acts by a product of
rank-one updates, whose determinant is computed in `Canon.Lemmas.Matrix.RankOneUpdates`.
-/

namespace Grid

namespace Diagram

open Matrix Burau

variable {n : ℕ} (G : Diagram n) (R : Type*) [CommRing R]

/-- The matrix that turns the labels of the strands, numbered by their positions on the
vertical line before the column `c`, into labels of the rows of the diagram: the label of a
row met by the line is the label of its strand, and the label of every other row is `0`. -/
def strandIncl (c : ℕ) : Matrix (Fin n) (Fin G.braidStrands) R :=
  Matrix.of fun r a => if r ∈ G.rowsBefore c ∧ G.rankBefore c r = (a : ℕ) then 1 else 0

variable {R}

/-- The label of a row met by the line is the label of its strand. -/
theorem strandIncl_mulVec_of_mem {c : ℕ} (hc : c ≤ n) {r : Fin n} (hr : r ∈ G.rowsBefore c)
    (v : Fin G.braidStrands → R) :
    (G.strandIncl R c).mulVec v r = v ⟨G.rankBefore c r, G.rankBefore_lt hc hr⟩ := by
  simp only [Matrix.mulVec, dotProduct, strandIncl, Matrix.of_apply, hr, true_and]
  rw [Finset.sum_eq_single ⟨G.rankBefore c r, G.rankBefore_lt hc hr⟩]
  · simp
  · intro b _ hb
    rw [if_neg, zero_mul]
    exact fun h => hb (Fin.ext h.symm)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The label of a row that is not met by the line is `0`. -/
theorem strandIncl_mulVec_of_notMem {c : ℕ} {r : Fin n} (hr : r ∉ G.rowsBefore c)
    (v : Fin G.braidStrands → R) : (G.strandIncl R c).mulVec v r = 0 := by
  simp [Matrix.mulVec, dotProduct, strandIncl, hr]

/-- After the last column the strands are labelled as before the first. -/
theorem strandIncl_grid : G.strandIncl R n = G.strandIncl R 0 := by
  unfold strandIncl rankBefore
  rw [G.rowsBefore_grid]

/-- In the positions of the strands the vector `strandVec` is `(1, u, u², …)`. -/
theorem strandVec_vecMul_strandIncl {c : ℕ} (hc : c ≤ n) (u : R) :
    Matrix.vecMul (G.strandVec u c) (G.strandIncl R c) = fixedVec u G.braidStrands := by
  funext a
  obtain ⟨r₀, ⟨h1, h2⟩, -⟩ := G.existsUnique_rankBefore_eq hc a.isLt
  simp only [Matrix.vecMul, dotProduct, strandIncl, Matrix.of_apply, strandVec, fixedVec]
  rw [Finset.sum_eq_single r₀]
  · simp [h1, h2]
  · intro r _ hr
    by_cases h3 : r ∈ G.rowsBefore c ∧ G.rankBefore c r = (a : ℕ)
    · exact absurd (G.eq_of_rankBefore_eq h3.1 h1 (h3.2.trans h2.symm)) hr
    · rw [if_neg h3, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The sum of the entries of `strandVec` does not depend on the column. -/
theorem sum_strandVec {c : ℕ} (hc : c ≤ n) (u : R) :
    ∑ r, G.strandVec u c r = ∑ a : Fin G.braidStrands, u ^ (a : ℕ) := by
  have h1 : ∑ r, G.strandVec u c r =
      G.strandVec u c ⬝ᵥ (G.strandIncl R c).mulVec (fun _ => 1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ∈ G.rowsBefore c
    · rw [G.strandIncl_mulVec_of_mem hc hr, mul_one]
    · rw [G.strandIncl_mulVec_of_notMem hr, mul_zero]
      simp [strandVec, hr]
  rw [h1, Matrix.dotProduct_mulVec, G.strandVec_vecMul_strandIncl hc]
  simp [dotProduct, fixedVec]

/-- All rows of the jump matrix have sum zero. -/
theorem sum_jumpMatrix (u : R) (i : Fin n) : ∑ j, G.jumpMatrix u i j = 0 := by
  simp only [jumpMatrix, Matrix.of_apply, Finset.sum_sub_distrib]
  rw [G.sum_strandVec (Nat.succ_le_of_lt i.isLt) u, G.sum_strandVec i.isLt.le u, sub_self]

/-- Labelling the rows by the strands and reading the labels of the strands off the rows gives
back the labels of the strands. -/
theorem strandIncl_transpose_mul_strandIncl {c : ℕ} (hc : c ≤ n) :
    (G.strandIncl R c).transpose * G.strandIncl R c = 1 := by
  ext a b
  obtain ⟨r₀, ⟨h1, h2⟩, -⟩ := G.existsUnique_rankBefore_eq hc a.isLt
  simp only [Matrix.mul_apply, Matrix.transpose_apply, strandIncl, Matrix.of_apply]
  rw [Finset.sum_eq_single r₀]
  · by_cases hab : a = b
    · subst hab
      simp [h1, h2]
    · have h3 : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      simp [h1, h2, h3, hab]
  · intro r _ hr
    by_cases h3 : r ∈ G.rowsBefore c ∧ G.rankBefore c r = (a : ℕ)
    · exact absurd (G.eq_of_rankBefore_eq h3.1 h1 (h3.2.trans h2.symm)) hr
    · rw [if_neg h3, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Reading the labels of the strands off the rows and labelling the rows again keeps the
labels of the rows met by the line and replaces the other labels by `0`. -/
theorem strandIncl_mul_transpose {c : ℕ} (hc : c ≤ n) :
    G.strandIncl R c * (G.strandIncl R c).transpose =
      Matrix.diagonal fun r => if r ∈ G.rowsBefore c then 1 else 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.transpose_apply, strandIncl, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases hr : r ∈ G.rowsBefore c
  · rw [Finset.sum_eq_single ⟨G.rankBefore c r, G.rankBefore_lt hc hr⟩]
    · by_cases hrs : r = s
      · subst hrs
        simp [hr]
      · have h3 : ¬ (s ∈ G.rowsBefore c ∧ G.rankBefore c s = G.rankBefore c r) :=
          fun h => hrs (G.eq_of_rankBefore_eq hr h.1 h.2.symm)
        simp [hr, hrs, h3]
    · intro b _ hb
      rw [if_neg, zero_mul]
      exact fun h => hb (Fin.ext h.2.symm)
    · exact fun h => absurd (Finset.mem_univ _) h
  · simp [hr]

/-- Forgetting the label of one strand is forgetting the label of its row. -/
theorem diagonal_mul_strandIncl_transpose {c : ℕ} (hc : c ≤ n) {r₀ : Fin n}
    (h₀ : r₀ ∈ G.rowsBefore c) :
    (Matrix.diagonal fun a : Fin G.braidStrands =>
        if a = ⟨G.rankBefore c r₀, G.rankBefore_lt hc h₀⟩ then (0 : R) else 1) *
      (G.strandIncl R c).transpose =
    (G.strandIncl R c).transpose * Matrix.diagonal fun r => if r = r₀ then (0 : R) else 1 := by
  ext a r
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Matrix.transpose_apply, strandIncl, Matrix.of_apply]
  by_cases h : r ∈ G.rowsBefore c ∧ G.rankBefore c r = (a : ℕ)
  · rw [if_pos h, one_mul, mul_one]
    by_cases hr : r = r₀
    · subst hr
      rw [if_pos rfl, if_pos (Fin.ext h.2.symm)]
    · rw [if_neg hr, if_neg]
      intro ha
      exact hr (G.eq_of_rankBefore_eq h.1 h₀ (h.2.trans (congrArg Fin.val ha)))
  · rw [if_neg h, mul_zero, zero_mul]

/-! ### The update of the labels across a column -/

variable (R)

/-- The diagonal part of the update of the labels of the rows across the column `j`: the old
label of the row of the `O` is forgotten. -/
def jumpDiag (j : ℕ) (r : Fin n) : R :=
  if h : j < n then (if r = G.O ⟨j, h⟩ then 0 else 1) else 1

/-- The column of the update of the labels across the column `j`: the new label is written in
the row of the `O`. -/
def jumpCol (j : ℕ) (r : Fin n) : R :=
  if h : j < n then (if r = G.O ⟨j, h⟩ then 1 else 0) else 0

variable {R}

/-- The row of the update of the labels across the column `j`: the coefficients of the new
label of the row of the `O`, read off the row `j` of the jump matrix. -/
def jumpRow (u : Rˣ) (j : ℕ) (s : Fin n) : R :=
  if h : j < n then (if s = G.O ⟨j, h⟩ then 1 else 0) -
    ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (j + 1) (G.O ⟨j, h⟩) * G.jumpMatrix (u : R) ⟨j, h⟩ s
  else 0

/-- The update of the labels across the column `i` replaces the label of the row of the `O`
by a combination of the labels and keeps the other labels. -/
theorem jumpUpdate_mulVec (u : Rˣ) (i : Fin n) (z : Fin n → R) (r : Fin n) :
    (Matrix.diagonal (G.jumpDiag R i) +
      Matrix.vecMulVec (G.jumpCol R i) (G.jumpRow u i)).mulVec z r =
      if r = G.O i then G.jumpRow u i ⬝ᵥ z else z r := by
  have h : (Matrix.vecMulVec (G.jumpCol R i) (G.jumpRow u i)).mulVec z r =
      G.jumpCol R i r * (G.jumpRow u i ⬝ᵥ z) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, h]
  simp only [jumpDiag, jumpCol, dif_pos i.isLt, Fin.eta]
  split_ifs <;> simp

/-- The entry of the jump matrix in the row of the `O` of its column. -/
theorem jumpMatrix_apply_O (u : R) (i : Fin n) :
    G.jumpMatrix u i (G.O i) = u ^ G.rankBefore (i + 1) (G.O i) := by
  simp [jumpMatrix, strandVec, G.O_mem_rowsBefore_succ i, G.O_notMem_rowsBefore i]

/-- The new label of the row of the `O` of a column does not depend on the labels of the rows
that are not met before the column. -/
theorem jumpRow_of_notMem (u : Rˣ) (i : Fin n) {s : Fin n} (hs : s ∉ G.rowsBefore i) :
    G.jumpRow u i s = 0 := by
  simp only [jumpRow, dif_pos i.isLt, Fin.eta]
  by_cases hO : s = G.O i
  · subst hO
    rw [if_pos rfl, G.jumpMatrix_apply_O, ← mul_pow, Units.inv_mul, one_pow, sub_self]
  · have hX : s ≠ G.X i := fun h => hs (h ▸ G.X_mem_rowsBefore i)
    have hs' : s ∉ G.rowsBefore (i + 1) := fun h => hs ((G.mem_rowsBefore_succ_iff i hX hO).1 h)
    simp [jumpMatrix, strandVec, hs, hs', hO]

/-- The word of the crossings made in the column `i`, in the generators of the braid group. -/
def columnWord (i : Fin n) : List (Fin (G.braidStrands - 1) × Bool) :=
  (G.columnLetters i).filterMap (letterOfNat G.braidStrands)

/-- **Across a column the strands that do not jump keep their labels.**  A row other than the
row of the `O` that is met after the column `i` has, after the column, the label it had before
the column. -/
theorem strandIncl_mulVec_timeMat_mulVec_of_ne (u : Rˣ) (i : Fin n)
    (v : Fin G.braidStrands → R) {r : Fin n} (hr : r ∈ G.rowsBefore (i + 1))
    (hO : r ≠ G.O i) :
    (G.strandIncl R (i + 1)).mulVec ((timeMat u (G.columnWord i)).mulVec v) r =
      (G.strandIncl R i).mulVec v r := by
  have hi : (i : ℕ) ≤ n := i.isLt.le
  have hi' : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  have hX : r ≠ G.X i := fun h => G.X_notMem_rowsBefore_succ i (h ▸ hr)
  have hr' : r ∈ G.rowsBefore i := (G.mem_rowsBefore_succ_iff i hX hO).1 hr
  rw [G.strandIncl_mulVec_of_mem hi' hr, G.strandIncl_mulVec_of_mem hi hr']
  have hrank := G.rankBefore_succ_add i r
  have hmX := G.X_mem_rowsBefore i
  unfold columnWord columnLetters
  split_ifs with h
  · -- the strand jumps upwards
    have hK := card_filter_lt_eq_of_lt hmX h
    have hle := G.rankBefore_le hi (G.O i)
    have hk : ((G.rowsBefore i).filter fun j => j < G.X i).card +
        ((G.rowsBefore i).filter fun j => G.X i < j ∧ j < G.O i).card < G.braidStrands := by
      unfold rankBefore at hle
      omega
    obtain ⟨sh1, sh2⟩ := timeMat_up_mulVec u hk v
    rcases lt_or_gt_of_ne hX with h1 | h1
    · have h2 := G.rankBefore_lt_rankBefore hr' h1
      have h3 : ¬ G.O i < r := not_lt.2 (h1.trans h).le
      rw [if_neg (not_lt.2 h1.le), if_neg h3] at hrank
      unfold rankBefore at h2 hrank
      rw [sh1 _ (Or.inl (by simp only; unfold rankBefore; omega))]
      congr 1
      exact Fin.ext (by simp only; unfold rankBefore; omega)
    · rcases lt_or_gt_of_ne hO with h4 | h4
      · have h2 := G.rankBefore_lt_rankBefore hmX h1
        have h3 := G.rankBefore_lt_rankBefore hr' h4
        rw [if_pos h1, if_neg (not_lt.2 h4.le)] at hrank
        unfold rankBefore at h2 h3 hrank
        exact sh2 _ _ (by simp only; unfold rankBefore; omega)
          (by simp only; unfold rankBefore; omega) (by simp only; unfold rankBefore; omega)
      · have h2 := G.rankBefore_mono i h4.le
        rw [if_pos h1, if_pos h4] at hrank
        unfold rankBefore at h2 hrank
        rw [sh1 _ (Or.inr (by simp only; unfold rankBefore; omega))]
        congr 1
        exact Fin.ext (by simp only; unfold rankBefore; omega)
  · -- the strand jumps downwards
    have hox : G.O i < G.X i := lt_of_le_of_ne (not_lt.1 h) (G.O_ne_X i)
    have hK := card_filter_lt_eq_of_gt (G.O_notMem_rowsBefore i) hox
    have hp := G.rankBefore_lt hi hmX
    unfold rankBefore at hp
    obtain ⟨sh1, sh2⟩ := timeMat_down_mulVec u
      (p := ((G.rowsBefore i).filter fun j => j < G.X i).card)
      (k := ((G.rowsBefore i).filter fun j => G.O i < j ∧ j < G.X i).card) (by omega) hp v
    rcases lt_or_gt_of_ne hX with h1 | h1
    · rcases lt_or_gt_of_ne hO with h4 | h4
      · have h2 := G.rankBefore_lt_rankBefore hr' h4
        rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h4.le)] at hrank
        unfold rankBefore at h2 hrank
        rw [sh1 _ (Or.inl (by simp only; unfold rankBefore; omega))]
        congr 1
        exact Fin.ext (by simp only; unfold rankBefore; omega)
      · have h2 := G.rankBefore_mono i h4.le
        have h3 := G.rankBefore_lt_rankBefore hr' h1
        rw [if_neg (not_lt.2 h1.le), if_pos h4] at hrank
        unfold rankBefore at h2 h3 hrank
        exact sh2 _ _ (by simp only; unfold rankBefore; omega)
          (by simp only; unfold rankBefore; omega) (by simp only; unfold rankBefore; omega)
    · have h2 := G.rankBefore_lt_rankBefore hmX h1
      rw [if_pos h1, if_pos (hox.trans h1)] at hrank
      unfold rankBefore at h2 hrank
      rw [sh1 _ (Or.inr (by simp only; unfold rankBefore; omega))]
      congr 1
      exact Fin.ext (by simp only; unfold rankBefore; omega)

/-- **The update of the labels across a column.**  Across the column `i` the labels of the
rows, read off the labels of the strands, change by the rank-one update of the column: the
label of the row of the `O` is replaced by a combination of the labels before the column, the
labels of the other rows met after the column are kept. -/
theorem strandIncl_mulVec_timeMat_mulVec (u : Rˣ) (i : Fin n) (v : Fin G.braidStrands → R)
    (r : Fin n) :
    (G.strandIncl R (i + 1)).mulVec ((timeMat u (G.columnWord i)).mulVec v) r =
      if r ∈ G.rowsBefore (i + 1) then
        (Matrix.diagonal (G.jumpDiag R i) +
          Matrix.vecMulVec (G.jumpCol R i) (G.jumpRow u i)).mulVec
            ((G.strandIncl R i).mulVec v) r
      else 0 := by
  have hi : (i : ℕ) ≤ n := i.isLt.le
  have hi' : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  by_cases hr : r ∈ G.rowsBefore (i + 1)
  · rw [if_pos hr, jumpUpdate_mulVec]
    by_cases hO : r = G.O i
    · subst hO
      rw [if_pos rfl]
      set w := (G.strandIncl R (i + 1)).mulVec ((timeMat u (G.columnWord i)).mulVec v) with hw
      set z := (G.strandIncl R i).mulVec v with hz
      have e1 : G.strandVec (u : R) (i + 1) ⬝ᵥ w = fixedVec (u : R) G.braidStrands ⬝ᵥ v := by
        rw [hw, Matrix.dotProduct_mulVec, G.strandVec_vecMul_strandIncl hi',
          fixedVec_dotProduct_timeMat_mulVec]
      have e2 : G.strandVec (u : R) i ⬝ᵥ z = fixedVec (u : R) G.braidStrands ⬝ᵥ v := by
        rw [hz, Matrix.dotProduct_mulVec, G.strandVec_vecMul_strandIncl hi]
      have e3 : ∀ s ∈ Finset.univ.erase (G.O i),
          G.strandVec (u : R) (i + 1) s * w s = G.strandVec (u : R) (i + 1) s * z s := by
        intro s hs
        by_cases hs' : s ∈ G.rowsBefore (i + 1)
        · rw [hw, hz,
            G.strandIncl_mulVec_timeMat_mulVec_of_ne u i v hs' (Finset.ne_of_mem_erase hs)]
        · simp [strandVec, hs']
      have e4 : z (G.O i) = 0 := G.strandIncl_mulVec_of_notMem (G.O_notMem_rowsBefore i) v
      have e5 : G.strandVec (u : R) (i + 1) (G.O i) = (u : R) ^ G.rankBefore (i + 1) (G.O i) := by
        simp [strandVec, G.O_mem_rowsBefore_succ i]
      have e6 : G.strandVec (u : R) (i + 1) ⬝ᵥ z =
          G.strandVec (u : R) (i + 1) ⬝ᵥ w -
            (u : R) ^ G.rankBefore (i + 1) (G.O i) * w (G.O i) := by
        simp only [dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (G.O i)),
          ← Finset.add_sum_erase (Finset.univ) (fun s => G.strandVec (u : R) (i + 1) s * w s)
            (Finset.mem_univ (G.O i)), Finset.sum_congr rfl e3, e4, e5]
        ring
      have e7 : G.jumpRow u i ⬝ᵥ z = z (G.O i) -
          ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (i + 1) (G.O i) *
            (G.strandVec (u : R) (i + 1) ⬝ᵥ z - G.strandVec (u : R) i ⬝ᵥ z) := by
        simp only [dotProduct, jumpRow, dif_pos i.isLt, Fin.eta, jumpMatrix, Matrix.of_apply,
          sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, mul_sub, Finset.mul_sum, mul_assoc]
      have e8 : ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (i + 1) (G.O i) *
          (u : R) ^ G.rankBefore (i + 1) (G.O i) = 1 := by
        rw [← mul_pow, Units.inv_mul, one_pow]
      rw [e7, e6, e1, e2, e4]
      linear_combination (-w (G.O i)) * e8
    · rw [if_neg hO]
      exact G.strandIncl_mulVec_timeMat_mulVec_of_ne u i v hr hO
  · rw [if_neg hr]
    exact G.strandIncl_mulVec_of_notMem hr _

/-- The update of the labels across the column `i` gives, in the rows met after the column,
the same result when the labels of the rows that are not met before the column are replaced
by `0`. -/
theorem jumpUpdate_mulVec_ite (u : Rˣ) (i : Fin n) (y : Fin n → R) {r : Fin n}
    (hr : r ∈ G.rowsBefore (i + 1)) :
    (Matrix.diagonal (G.jumpDiag R i) +
      Matrix.vecMulVec (G.jumpCol R i) (G.jumpRow u i)).mulVec
        (fun s => if s ∈ G.rowsBefore i then y s else 0) r =
    (Matrix.diagonal (G.jumpDiag R i) +
      Matrix.vecMulVec (G.jumpCol R i) (G.jumpRow u i)).mulVec y r := by
  rw [jumpUpdate_mulVec, jumpUpdate_mulVec]
  by_cases hO : r = G.O i
  · rw [if_pos hO, if_pos hO]
    refine Finset.sum_congr rfl fun s _ => ?_
    beta_reduce
    by_cases hs : s ∈ G.rowsBefore i
    · rw [if_pos hs]
    · rw [if_neg hs, G.jumpRow_of_notMem u i hs, zero_mul, zero_mul]
  · rw [if_neg hO, if_neg hO]
    have hX : r ≠ G.X i := fun h => G.X_notMem_rowsBefore_succ i (h ▸ hr)
    rw [if_pos ((G.mem_rowsBefore_succ_iff i hX hO).1 hr)]

/-- The word of the crossings made in the first `k` columns. -/
def prefixWord (k : ℕ) : List (Fin (G.braidStrands - 1) × Bool) :=
  ((List.finRange n).take k).flatMap G.columnWord

/-- The crossings of the first `k + 1` columns are those of the first `k` columns followed by
those of the column `k`. -/
theorem prefixWord_succ {k : ℕ} (hk : k < n) :
    G.prefixWord (k + 1) = G.prefixWord k ++ G.columnWord ⟨k, hk⟩ := by
  unfold prefixWord
  have h : (List.finRange n)[k]? = some ⟨k, hk⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_finRange]
    rfl
  rw [List.take_add_one, List.flatMap_append, h]
  simp

/-- The crossings of all columns form the braid word of the diagram. -/
theorem prefixWord_grid : G.prefixWord n = G.braidWord := by
  unfold prefixWord braidWord braidLetters columnWord
  rw [List.take_of_length_le (by simp), List.filterMap_flatMap]
  rfl

/-- **The labels of the rows after `k` columns.**  Reading the first `k` columns of the braid
word acts on the labels of the rows met after these columns as the product of the rank-one
updates of these columns. -/
theorem strandIncl_mulVec_timeMat_prefixWord (u : Rˣ) {k : ℕ} (hk : k ≤ n)
    (v : Fin G.braidStrands → R) (r : Fin n) :
    (G.strandIncl R k).mulVec ((timeMat u (G.prefixWord k)).mulVec v) r =
      if r ∈ G.rowsBefore k then
        (Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) k).mulVec
          ((G.strandIncl R 0).mulVec v) r
      else 0 := by
  induction k generalizing r with
  | zero =>
    have h : G.prefixWord 0 = [] := rfl
    rw [h, timeMat_nil, Matrix.one_mulVec, Matrix.updateProd, Matrix.one_mulVec]
    split_ifs with hr
    · rfl
    · exact G.strandIncl_mulVec_of_notMem hr v
  | succ k ih =>
    have hk' : k < n := hk
    have h1 := G.strandIncl_mulVec_timeMat_mulVec u ⟨k, hk'⟩
      ((timeMat u (G.prefixWord k)).mulVec v) r
    have h2 : (G.strandIncl R k).mulVec ((timeMat u (G.prefixWord k)).mulVec v) =
        fun s => if s ∈ G.rowsBefore k then
          (Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) k).mulVec
            ((G.strandIncl R 0).mulVec v) s
        else 0 := funext fun s => ih hk'.le s
    simp only at h1
    rw [G.prefixWord_succ hk', timeMat_append, ← Matrix.mulVec_mulVec, h1, h2]
    by_cases hr : r ∈ G.rowsBefore (k + 1)
    · rw [if_pos hr, if_pos hr]
      have h3 := G.jumpUpdate_mulVec_ite u ⟨k, hk'⟩
        ((Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) k).mulVec
          ((G.strandIncl R 0).mulVec v)) (r := r) hr
      simp only at h3
      rw [h3, Matrix.updateProd, ← Matrix.mulVec_mulVec]
    · rw [if_neg hr, if_neg hr]

/-- **The braid word acts by a product of rank-one updates.**  In the labels of the rows met
before the first column, the braid word of the diagram acts as the product of the rank-one
updates of all the columns. -/
theorem strandIncl_mul_timeMat_braidWord (u : Rˣ) :
    G.strandIncl R 0 * timeMat u G.braidWord =
      (Matrix.diagonal fun r => if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
        Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) n * G.strandIncl R 0 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  funext r
  have h := G.strandIncl_mulVec_timeMat_prefixWord u le_rfl v r
  rw [G.strandIncl_grid, G.prefixWord_grid, G.rowsBefore_grid] at h
  rw [← Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-! ### The determinant -/

/-- The diagonal parts of the updates of the columns `a, …, b - 1`, in the row of the `O` of
the column `i`: they multiply to `0` if `i` is one of these columns and to `1` otherwise. -/
theorem updateDiag_jumpDiag_O {a b : ℕ} (hb : b ≤ n) (i : Fin n) :
    Matrix.updateDiag (G.jumpDiag R) a b (G.O i) =
      if a ≤ (i : ℕ) ∧ (i : ℕ) < b then 0 else 1 := by
  unfold Matrix.updateDiag
  split_ifs with h
  · refine Finset.prod_eq_zero (Finset.mem_Ico.2 h) ?_
    simp [jumpDiag]
  · refine Finset.prod_eq_one fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hjn : j < n := lt_of_lt_of_le hj.2 hb
    rw [jumpDiag, dif_pos hjn, if_neg]
    intro h1
    have h2 : (i : ℕ) = j := congrArg Fin.val (G.O.injective h1)
    omega

/-- The diagonal parts of the updates of all the columns multiply to zero. -/
theorem updateDiag_jumpDiag_eq_zero (r : Fin n) :
    Matrix.updateDiag (G.jumpDiag R) 0 n r = 0 := by
  have h := G.updateDiag_jumpDiag_O (R := R) (a := 0) le_rfl (G.O.symm r)
  rw [Equiv.apply_symm_apply, if_pos ⟨Nat.zero_le _, (G.O.symm r).isLt⟩] at h
  exact h

/-- The coefficient of the label of the row of the `O` of the column `i` in the new label
made by the column `a`. -/
theorem jumpRow_apply_O (u : Rˣ) (a i : Fin n) :
    G.jumpRow u a (G.O i) = (if i = a then 1 else 0) -
      ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (a + 1) (G.O a) * G.jumpMatrix (u : R) a (G.O i) := by
  simp only [jumpRow, dif_pos a.isLt, Fin.eta, G.O.injective.eq_iff]

/-- The new label made by the column `a` does not depend on the label of the row of the `O`
of a later column, unless that row is met before the first column. -/
theorem jumpRow_apply_O_eq_zero (u : Rˣ) {a i : Fin n} (hai : a ≤ i)
    (hi : G.O i ∉ G.rowsBefore 0) : G.jumpRow u a (G.O i) = 0 := by
  refine G.jumpRow_of_notMem u a fun h => hi (G.mem_rowsBefore_zero_of_le h ?_)
  rw [Equiv.symm_apply_apply]
  exact hai

/-- The minor of the jump matrix without its last row and the column of the last `O`, in
terms of the minor without its last row and its last column. -/
theorem det_submatrix_jumpMatrix_O {k : ℕ} (G : Diagram (k + 1)) (u : R) :
    ((G.jumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det =
      ((Equiv.Perm.sign G.O : ℤˣ) : ℤ) •
        ((G.jumpMatrix u).submatrix Fin.castSucc Fin.castSucc).det := by
  have h1 : ∀ A : Matrix (Fin (k + 1)) (Fin (k + 1)) R,
      (A.submatrix Fin.castSucc Fin.castSucc).det =
        (A.updateRow (Fin.last k) (Pi.single (Fin.last k) 1)).det := by
    intro A
    rw [← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last]
    simp
  have h2 : ((G.jumpMatrix u).submatrix id G.O).updateRow (Fin.last k)
      (Pi.single (Fin.last k) 1) =
      ((G.jumpMatrix u).updateRow (Fin.last k) (Pi.single (G.O (Fin.last k)) 1)).submatrix
        id G.O := by
    ext a i
    by_cases ha : a = Fin.last k
    · subst ha
      simp [Matrix.updateRow_self, Pi.single_apply, G.O.injective.eq_iff]
    · simp [Matrix.updateRow_ne ha]
  have h3 : ((G.jumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)) =
      ((G.jumpMatrix u).submatrix id G.O).submatrix Fin.castSucc Fin.castSucc := rfl
  rw [h3, h1, h2, Matrix.det_permute', h1,
    Matrix.det_updateRow_single_eq_of_sum_eq_zero _ (G.sum_jumpMatrix u) (Fin.last k)
      (G.O (Fin.last k)) (Fin.last k)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign G.O) with h | h <;> simp [h]

/-- **The jump matrix and the Burau matrix.**  For a grid diagram `G` of grid number `k + 1`
and a unit `u` of a commutative ring, the minor of the jump matrix of `G` without its last row
and its last column is the sign of the permutation `G.O`, times the product over the columns of
the powers of `u` with exponent the position to which the strand of the column jumps, times
the Alexander determinant, with parameters `u` and `1`, of the braid of `G`. -/
theorem det_submatrix_jumpMatrix {k : ℕ} (G : Diagram (k + 1)) (u : Rˣ) :
    ((G.jumpMatrix (u : R)).submatrix Fin.castSucc Fin.castSucc).det =
      ((Equiv.Perm.sign G.O : ℤˣ) : ℤ) •
        ((∏ i : Fin (k + 1), (u : R) ^ G.rankBefore (i + 1) (G.O i)) *
          Burau.alex u 1 (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord))) := by
  -- the row of the last `O`, and the position of its strand before the first column
  have h₀ : G.O (Fin.last k) ∈ G.rowsBefore 0 := by
    have h := G.O_mem_rowsBefore_succ (Fin.last k)
    rwa [Fin.val_last, G.rowsBefore_grid] at h
  have hq : G.rankBefore 0 (G.O (Fin.last k)) =
      G.rankBefore ((Fin.last k : Fin (k + 1)) + 1) (G.O (Fin.last k)) := by
    rw [Fin.val_last]
    unfold rankBefore
    rw [G.rowsBefore_grid]
  set q : Fin G.braidStrands :=
    ⟨G.rankBefore 0 (G.O (Fin.last k)), G.rankBefore_lt (Nat.zero_le _) h₀⟩ with hqdef
  set ι := G.strandIncl R 0 with hι
  set P := Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) (k + 1) with hP
  set M := timeMat u G.braidWord with hM
  -- the Alexander determinant as a determinant of the action on the labels of the strands
  have hA : ((1 - M).updateRow q (Pi.single q 1)).det =
      Burau.alex u 1 (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)) *
        (u : R) ^ G.rankBefore ((Fin.last k : Fin (k + 1)) + 1) (G.O (Fin.last k)) := by
    rw [← hq]
    exact det_updateRow_one_sub_timeMat u G.braidWord q
  have hB : (1 - M).updateRow q (Pi.single q 1) =
      1 - (Matrix.diagonal fun a : Fin G.braidStrands => if a = q then (0 : R) else 1) * M := by
    ext a b
    rw [Matrix.sub_apply, Matrix.diagonal_mul]
    by_cases ha : a = q
    · subst ha
      simp [Matrix.updateRow_self, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [ha]
  -- the action on the labels of the strands through the labels of the rows
  have hι1 := G.strandIncl_transpose_mul_strandIncl (R := R) (Nat.zero_le (k + 1))
  have hι2 := G.strandIncl_mul_transpose (R := R) (Nat.zero_le (k + 1))
  have hι3 := G.diagonal_mul_strandIncl_transpose (R := R) (Nat.zero_le (k + 1)) h₀
  have hG := G.strandIncl_mul_timeMat_braidWord (R := R) u
  have hC : M = ι.transpose * P * ι := by
    have h1 : ι.transpose * (ι * M) = M := by
      rw [← Matrix.mul_assoc, hι1, Matrix.one_mul]
    rw [← h1, hG, ← hι2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hι1,
      Matrix.one_mul]
  have hD : (Matrix.diagonal fun a : Fin G.braidStrands => if a = q then (0 : R) else 1) * M =
      (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) *
        P * ι := by
    rw [hC, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hι3]
  -- the determinant of the product of the rank-one updates
  have hE := Matrix.det_one_sub_mul_updateProd_mul (k + 1) (G.jumpDiag R) (G.jumpCol R)
    (G.jumpRow u) (G.updateDiag_jumpDiag_eq_zero (R := R))
    (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) ι
  -- the matrix of the triangular system
  have hF : (1 - Matrix.updateLower (k + 1) (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) -
      Matrix.updateInit (k + 1) (G.jumpDiag R) (G.jumpRow u) * ι *
        (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) *
        Matrix.updateWrite (k + 1) (G.jumpDiag R) (G.jumpCol R)) =
      Matrix.of fun a i : Fin (k + 1) => if i = Fin.last k then (if a = Fin.last k then 1 else 0)
        else ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (a + 1) (G.O a) *
          G.jumpMatrix (u : R) a (G.O i) := by
    have hVW : Matrix.updateInit (k + 1) (G.jumpDiag R) (G.jumpRow u) * ι *
        (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) =
        Matrix.updateInit (k + 1) (G.jumpDiag R) (G.jumpRow u) *
          Matrix.diagonal fun r => (if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
            (if r = G.O (Fin.last k) then 0 else 1) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ι, hι2, Matrix.diagonal_mul_diagonal]
    rw [hVW]
    ext a i
    have hsum : (Matrix.updateInit (k + 1) (G.jumpDiag R) (G.jumpRow u) *
        (Matrix.diagonal fun r => (if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
            (if r = G.O (Fin.last k) then 0 else 1)) *
        Matrix.updateWrite (k + 1) (G.jumpDiag R) (G.jumpCol R)) a i =
        G.jumpRow u a (G.O i) * (if (i : ℕ) < (a : ℕ) then 0 else 1) *
          ((if G.O i ∈ G.rowsBefore 0 then (1 : R) else 0) *
            (if i = Fin.last k then 0 else 1)) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (G.O i)]
      · rw [Matrix.mul_diagonal]
        simp only [Matrix.updateInit, Matrix.updateWrite, Matrix.of_apply]
        have hd1 : Matrix.updateDiag (G.jumpDiag R) 0 a (G.O i) =
            if (i : ℕ) < (a : ℕ) then 0 else 1 := by
          rw [G.updateDiag_jumpDiag_O a.isLt.le]
          simp
        have hd2 : Matrix.updateDiag (G.jumpDiag R) (i + 1) (k + 1) (G.O i) = 1 := by
          rw [G.updateDiag_jumpDiag_O le_rfl, if_neg]
          omega
        have hc : G.jumpCol R i (G.O i) = 1 := by
          rw [jumpCol, dif_pos i.isLt]
          simp
        rw [hd1, hd2, hc]
        simp only [G.O.injective.eq_iff]
        ring
      · intro s _ hs
        simp only [Matrix.updateWrite, Matrix.of_apply, jumpCol, dif_pos i.isLt, Fin.eta]
        rw [if_neg hs, mul_zero, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hlow : Matrix.updateLower (k + 1) (G.jumpDiag R) (G.jumpCol R) (G.jumpRow u) a i =
        if i < a then G.jumpRow u a (G.O i) else 0 := by
      simp only [Matrix.updateLower, Matrix.of_apply]
      split_ifs with hia
      · rw [Finset.sum_eq_single (G.O i)]
        · have hd : Matrix.updateDiag (G.jumpDiag R) (i + 1) a (G.O i) = 1 := by
            rw [G.updateDiag_jumpDiag_O a.isLt.le, if_neg]
            omega
          have hc : G.jumpCol R i (G.O i) = 1 := by
            rw [jumpCol, dif_pos i.isLt]
            simp
          rw [hd, hc, mul_one, mul_one]
        · intro s _ hs
          simp only [jumpCol, dif_pos i.isLt, Fin.eta]
          rw [if_neg hs, mul_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      · rfl
    rw [Matrix.sub_apply, Matrix.sub_apply, hsum, hlow, Matrix.of_apply, Matrix.one_apply]
    have hrow := G.jumpRow_apply_O u a i
    have hone : (if a = i then (1 : R) else 0) = if i = a then 1 else 0 := by
      simp only [eq_comm]
    by_cases hi : i = Fin.last k
    · subst hi
      have h1 : ¬ Fin.last k < a := not_lt.2 (Fin.le_last a)
      simp [h1]
    · simp only [hi, ↓reduceIte, mul_one]
      rw [hone]
      by_cases hia : i < a
      · have h1 : (i : ℕ) < (a : ℕ) := hia
        simp only [hia, h1, ↓reduceIte, mul_zero, zero_mul, sub_zero]
        linear_combination (-1 : R) * hrow
      · have h1 : ¬ (i : ℕ) < (a : ℕ) := hia
        simp only [hia, h1, ↓reduceIte, mul_one, sub_zero]
        by_cases hmem : G.O i ∈ G.rowsBefore 0
        · simp only [hmem, ↓reduceIte, mul_one]
          linear_combination (-1 : R) * hrow
        · have h0 := G.jumpRow_apply_O_eq_zero u (not_lt.1 hia) hmem
          simp only [hmem, ↓reduceIte, mul_zero, sub_zero]
          rw [h0] at hrow
          linear_combination (-1 : R) * hrow
  -- the determinant of that matrix
  have hH : (Matrix.of fun a i : Fin (k + 1) =>
      if i = Fin.last k then (if a = Fin.last k then (1 : R) else 0)
        else ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (a + 1) (G.O a) *
          G.jumpMatrix (u : R) a (G.O i)).det =
      (∏ a : Fin k, ((u⁻¹ : Rˣ) : R) ^
        G.rankBefore ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc)) *
        ((G.jumpMatrix (u : R)).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_transpose]
    have h1 : (Matrix.of fun a i : Fin (k + 1) =>
        if i = Fin.last k then (if a = Fin.last k then (1 : R) else 0)
          else ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (a + 1) (G.O a) *
            G.jumpMatrix (u : R) a (G.O i)).transpose =
        (Matrix.of fun a i : Fin (k + 1) =>
          if i = Fin.last k then (if a = Fin.last k then (1 : R) else 0)
            else ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (a + 1) (G.O a) *
              G.jumpMatrix (u : R) a (G.O i)).transpose.updateRow (Fin.last k)
                (Pi.single (Fin.last k) 1) := by
      ext i a
      by_cases hi : i = Fin.last k
      · subst hi
        simp [Matrix.updateRow_self, Pi.single_apply]
      · rw [Matrix.updateRow_ne hi]
    rw [h1, ← Matrix.adjugate_apply, Matrix.adjugate_fin_succ_eq_det_submatrix,
      Fin.succAbove_last, ← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_transpose]
    have h2 : (-1 : R) ^ ((Fin.last k : Fin (k + 1)) + (Fin.last k : Fin (k + 1)) : ℕ) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    rw [h2, one_mul]
    congr 1
    ext a i
    rw [Matrix.diagonal_mul]
    simp [Fin.castSucc_ne_last]
  -- assembling
  have hu : ∀ a : Fin (k + 1), ((u⁻¹ : Rˣ) : R) ^ G.rankBefore (a + 1) (G.O a) *
      (u : R) ^ G.rankBefore (a + 1) (G.O a) = 1 := by
    intro a
    rw [← mul_pow, Units.inv_mul, one_pow]
  have hprod : (∏ a : Fin k, ((u⁻¹ : Rˣ) : R) ^
      G.rankBefore ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc)) *
      (∏ a : Fin k, (u : R) ^
        G.rankBefore ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => hu a.castSucc
  have hkey : Burau.alex u 1 (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)) *
      (u : R) ^ G.rankBefore ((Fin.last k : Fin (k + 1)) + 1) (G.O (Fin.last k)) =
      (∏ a : Fin k, ((u⁻¹ : Rˣ) : R) ^
        G.rankBefore ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc)) *
        (((Equiv.Perm.sign G.O : ℤˣ) : ℤ) •
          ((G.jumpMatrix (u : R)).submatrix Fin.castSucc Fin.castSucc).det) := by
    rw [← G.det_submatrix_jumpMatrix_O, ← hH, ← hF, ← hE, ← hD, ← hB, hA]
  rw [Fin.prod_univ_castSucc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign G.O) with h | h
  · rw [h] at hkey ⊢
    simp only [Units.val_one, one_smul] at hkey ⊢
    linear_combination
      (-(∏ a : Fin k, (u : R) ^ G.rankBefore ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc)))
        * hkey +
      (-((G.jumpMatrix (u : R)).submatrix Fin.castSucc Fin.castSucc).det) * hprod
  · rw [h] at hkey ⊢
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at hkey ⊢
    linear_combination
      (∏ a : Fin k, (u : R) ^ G.rankBefore ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc))
        * hkey +
      (-((G.jumpMatrix (u : R)).submatrix Fin.castSucc Fin.castSucc).det) * hprod

end Diagram

end Grid
