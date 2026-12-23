/-
The coloured jump matrix of a grid diagram and the coloured Burau matrix of its braid.
-/
import Canon.Lemmas.Burau.ColouredJump
import Canon.Lemmas.Grid.ColouredJumpMatrix
import Canon.Lemmas.Grid.StrandLabel

/-!
# The coloured jump matrix of a grid diagram and the coloured Burau matrix of its braid

Let `G` be a grid diagram of grid number `k + 1` whose rows carry colours `u j`, units of a
commutative ring, the rows of the `X` and of the `O` of every column having the same colour.
The strands of the braid of `G` then carry the colours of their rows
(`Grid.Diagram.strandColour`), and the braid word acts on the labels of the strands by the
matrix `Burau.colTimeMat G.braidWord (G.strandColour u 0)`, the coloured Burau matrix of the
reversed word.  The minor of the coloured jump matrix of `G` without its last row and the column
of the last `O` is a product of colours times a principal minor of one minus this matrix
(`Grid.Diagram.det_updateRow_one_sub_colTimeMat`), and so is the determinant of the matrix of
the weights of all points of the grid, up to the factors `u j - 1`
(`Grid.Diagram.det_colouredWeight_eq`).

The proof labels the strands of the braid by the rows of the diagram.  Across the column `i`
only the label of the strand that jumps changes, and the new label in the row of the `O` is a
combination of the old labels whose coefficients are read off the row `i` of the coloured jump
matrix (`Grid.Diagram.strandIncl_mulVec_colTimeMat_mulVec`).  The braid thus acts by a product
of rank-one updates, whose determinant is computed in `Canon.Lemmas.Matrix.RankOneUpdates`.
-/

namespace Grid

namespace Diagram

open Matrix Burau

variable {n : ℕ} (G : Diagram n) {R : Type*} [CommRing R]

/-! ### The colours of the strands -/

/-- The colour of the strand in position `a` on the vertical line before the column `c`, for
colours `u` of the rows: the colour of the row of that strand. -/
def strandColour (u : Fin n → Rˣ) (c : ℕ) (a : Fin G.braidStrands) : Rˣ :=
  ∏ r ∈ (G.rowsBefore c).filter (fun r => G.rankBefore c r = (a : ℕ)), u r

/-- The colour of the strand of a row met before the column `c` is the colour of the row. -/
theorem strandColour_rankBefore (u : Fin n → Rˣ) {c : ℕ} (hc : c ≤ n) {r : Fin n}
    (hr : r ∈ G.rowsBefore c) :
    G.strandColour u c ⟨G.rankBefore c r, G.rankBefore_lt hc hr⟩ = u r := by
  have h : (G.rowsBefore c).filter (fun r' => G.rankBefore c r' = G.rankBefore c r) = {r} := by
    ext r'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => G.eq_of_rankBefore_eq h.1 hr h.2, ?_⟩
    rintro rfl
    exact ⟨hr, rfl⟩
  rw [strandColour, h, Finset.prod_singleton]

/-- The colour of a strand before the first column is the colour of its row. -/
theorem strandColour_zero (u : Fin n → Rˣ) (a : Fin G.braidStrands) :
    G.strandColour u 0 a = u (G.strandRow a) := by
  have h := G.strandColour_rankBefore u (Nat.zero_le n) (G.strandRow_mem a)
  have ha : (⟨G.rankBefore 0 (G.strandRow a),
      G.rankBefore_lt (Nat.zero_le n) (G.strandRow_mem a)⟩ : Fin G.braidStrands) = a :=
    Fin.ext (G.rankBefore_strandRow a)
  rwa [ha] at h

/-- The row of the `O` of the last column is met before the first column. -/
theorem O_last_mem_rowsBefore_zero {k : ℕ} (G : Diagram (k + 1)) :
    G.O (Fin.last k) ∈ G.rowsBefore 0 := by
  have h := G.O_mem_rowsBefore_succ (Fin.last k)
  rwa [Fin.val_last, G.rowsBefore_grid] at h

/-- Before the first column, the strand in the position of the row of the `O` of the last
column has the colour of that row. -/
theorem strandColour_zero_O_last {k : ℕ} (G : Diagram (k + 1)) (u : Fin (k + 1) → Rˣ)
    (q : Fin G.braidStrands) (hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last k))) :
    G.strandColour u 0 q = u (G.O (Fin.last k)) := by
  have h := G.strandColour_rankBefore u (Nat.zero_le (k + 1)) G.O_last_mem_rowsBefore_zero
  have hq' : q = ⟨G.rankBefore 0 (G.O (Fin.last k)),
      G.rankBefore_lt (Nat.zero_le _) G.O_last_mem_rowsBefore_zero⟩ := Fin.ext hq
  rwa [← hq'] at h

/-- The weight of a row met before the column `c` is the product of the colours of the strands
in the positions below the position of the row. -/
theorem colFixedVec_strandColour (u : Fin n → Rˣ) {c : ℕ} (hc : c ≤ n) {r : Fin n}
    (hr : r ∈ G.rowsBefore c) :
    colFixedVec (G.strandColour u c) ⟨G.rankBefore c r, G.rankBefore_lt hc hr⟩ =
      (G.colouredWeight u c r : R) := by
  rw [colouredWeight_val, colFixedVec]
  symm
  refine Finset.prod_bij
    (fun r' h => (⟨G.rankBefore c r', G.rankBefore_lt hc (Finset.mem_filter.1 h).1⟩ :
      Fin G.braidStrands)) (fun r' h => ?_) (fun r₁ h₁ r₂ h₂ h => ?_) (fun b hb => ?_)
    (fun r' h => ?_)
  · rw [Finset.mem_filter] at h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, G.rankBefore_lt_rankBefore h.1 h.2⟩
  · exact G.eq_of_rankBefore_eq (Finset.mem_filter.1 h₁).1 (Finset.mem_filter.1 h₂).1
      (congrArg Fin.val h)
  · obtain ⟨r', ⟨h1, h2⟩, -⟩ := G.existsUnique_rankBefore_eq hc b.isLt
    have hb' : (b : ℕ) < G.rankBefore c r := Fin.lt_def.1 (Finset.mem_filter.1 hb).2
    have hlt : r' < r := by
      by_contra hge
      have := G.rankBefore_mono c (not_lt.1 hge)
      omega
    exact ⟨r', Finset.mem_filter.2 ⟨h1, hlt⟩, Fin.ext h2⟩
  · rw [G.strandColour_rankBefore u hc (Finset.mem_filter.1 h).1]

/-- In the positions of the strands the vector of the weights of the strands is the vector of
the products of the colours of the lower positions. -/
theorem colouredStrandVec_vecMul_strandIncl (u : Fin n → Rˣ) {c : ℕ} (hc : c ≤ n) :
    Matrix.vecMul (G.colouredStrandVec u c) (G.strandIncl R c) =
      colFixedVec (G.strandColour u c) := by
  funext a
  obtain ⟨r₀, ⟨h1, h2⟩, -⟩ := G.existsUnique_rankBefore_eq hc a.isLt
  have ha : a = ⟨G.rankBefore c r₀, G.rankBefore_lt hc h1⟩ := Fin.ext h2.symm
  simp only [Matrix.vecMul, dotProduct, strandIncl, Matrix.of_apply, colouredStrandVec]
  rw [Finset.sum_eq_single r₀]
  · rw [if_pos h1, if_pos ⟨h1, h2⟩, mul_one, ha, G.colFixedVec_strandColour u hc h1]
  · intro r _ hr
    by_cases h3 : r ∈ G.rowsBefore c ∧ G.rankBefore c r = (a : ℕ)
    · exact absurd (G.eq_of_rankBefore_eq h3.1 h1 (h3.2.trans h2.symm)) hr
    · rw [if_neg h3, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **Across a column the strands keep their colours**, when the rows of the `X` and of the `O`
of the column have the same colour: the colours of the strands after the column `i` are the
colours before it, carried along the permutation of the strands of the column. -/
theorem strandColour_succ {u : Fin n → Rˣ} (hu : ∀ i, u (G.X i) = u (G.O i)) (i : Fin n) :
    G.strandColour u (i + 1) =
      G.strandColour u i ∘ ⇑(Braid.strandPerm (G.columnWord i))⁻¹ := by
  funext b
  obtain ⟨r, ⟨hr, hrank⟩, -⟩ := G.existsUnique_rankBefore_eq i.isLt.le
    ((Braid.strandPerm (G.columnWord i))⁻¹ b).isLt
  have ha : (Braid.strandPerm (G.columnWord i))⁻¹ b =
      ⟨G.rankBefore i r, G.rankBefore_lt i.isLt.le hr⟩ := Fin.ext hrank.symm
  have hO : r ≠ G.O i := fun h => G.O_notMem_rowsBefore i (h ▸ hr)
  have hr' : (if r = G.X i then G.O i else r) ∈ G.rowsBefore (i + 1) := by
    split_ifs with hX
    · exact G.O_mem_rowsBefore_succ i
    · exact (G.mem_rowsBefore_succ_iff i hX hO).2 hr
  have hb : b = ⟨G.rankBefore (i + 1) (if r = G.X i then G.O i else r),
      G.rankBefore_lt (Nat.succ_le_of_lt i.isLt) hr'⟩ := by
    have h1 := G.strandPerm_columnWord_val i hr
    rw [← ha, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact Fin.ext h1
  rw [Function.comp_apply, ha, G.strandColour_rankBefore u i.isLt.le hr, hb,
    G.strandColour_rankBefore u (Nat.succ_le_of_lt i.isLt) hr']
  split_ifs with hX
  · rw [hX, hu]
  · rfl

/-- The colours of the strands after the first `k` columns are the colours before the first
column, carried along the permutation of the strands of these columns. -/
theorem strandColour_prefixWord {u : Fin n → Rˣ} (hu : ∀ i, u (G.X i) = u (G.O i)) {k : ℕ}
    (hk : k ≤ n) :
    G.strandColour u k = G.strandColour u 0 ∘ ⇑(Braid.strandPerm (G.prefixWord k))⁻¹ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < n := hk
    have h := G.strandColour_succ hu ⟨k, hk'⟩
    simp only at h
    rw [h, ih hk'.le, G.prefixWord_succ hk', Braid.strandPerm_append, _root_.mul_inv_rev]
    rfl

/-- After the last column the strands have the colours that they have before the first. -/
theorem strandColour_grid (u : Fin n → Rˣ) : G.strandColour u n = G.strandColour u 0 := by
  funext a
  simp only [strandColour, G.rowsBefore_grid, G.rankBefore_grid]

/-- **The braid of a grid diagram preserves the colours of its strands**, when the rows of the
`X` and of the `O` of every column have the same colour. -/
theorem strandColour_comp_strandPerm_inv {u : Fin n → Rˣ} (hu : ∀ i, u (G.X i) = u (G.O i)) :
    G.strandColour u 0 ∘ ⇑(Braid.strandPerm G.braidWord)⁻¹ = G.strandColour u 0 := by
  rw [← G.prefixWord_grid, ← G.strandColour_prefixWord hu le_rfl, G.strandColour_grid]

/-! ### The update of the labels across a column -/

/-- The row of the update of the labels across the column `j`: the coefficients of the new
label of the row of the `O`, read off the row `j` of the coloured jump matrix. -/
def colouredJumpRow (u : Fin n → Rˣ) (j : ℕ) (s : Fin n) : R :=
  if h : j < n then (if s = G.O ⟨j, h⟩ then 1 else 0) -
    (((G.colouredWeight u (j + 1) (G.O ⟨j, h⟩))⁻¹ : Rˣ) : R) * G.colouredJumpMatrix u ⟨j, h⟩ s
  else 0

/-- A rank-one update of the labels across the column `i`, with any row of coefficients,
replaces the label of the row of the `O` by the combination of the labels with these
coefficients and keeps the other labels. -/
theorem jumpDiag_add_vecMulVec_mulVec (i : Fin n) (ρ z : Fin n → R) (r : Fin n) :
    (Matrix.diagonal (G.jumpDiag R i) + Matrix.vecMulVec (G.jumpCol R i) ρ).mulVec z r =
      if r = G.O i then ρ ⬝ᵥ z else z r := by
  have h : (Matrix.vecMulVec (G.jumpCol R i) ρ).mulVec z r = G.jumpCol R i r * (ρ ⬝ᵥ z) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, h]
  simp only [jumpDiag, jumpCol, dif_pos i.isLt, Fin.eta]
  split_ifs <;> simp

/-- The entry of the coloured jump matrix in the row of the `O` of its column. -/
theorem colouredJumpMatrix_apply_O (u : Fin n → Rˣ) (i : Fin n) :
    G.colouredJumpMatrix u i (G.O i) = (G.colouredWeight u (i + 1) (G.O i) : R) := by
  simp [colouredJumpMatrix, colouredStrandVec, G.O_mem_rowsBefore_succ i,
    G.O_notMem_rowsBefore i]

/-- The new label of the row of the `O` of a column does not depend on the labels of the rows
that are not met before the column. -/
theorem colouredJumpRow_of_notMem (u : Fin n → Rˣ) (i : Fin n) {s : Fin n}
    (hs : s ∉ G.rowsBefore i) : G.colouredJumpRow u i s = 0 := by
  simp only [colouredJumpRow, dif_pos i.isLt, Fin.eta]
  by_cases hO : s = G.O i
  · subst hO
    rw [if_pos rfl, G.colouredJumpMatrix_apply_O, Units.inv_mul, sub_self]
  · have hX : s ≠ G.X i := fun h => hs (h ▸ G.X_mem_rowsBefore i)
    have hs' : s ∉ G.rowsBefore (i + 1) := fun h => hs ((G.mem_rowsBefore_succ_iff i hX hO).1 h)
    simp [colouredJumpMatrix, colouredStrandVec, hs, hs', hO]

/-- **Across a column the strands that do not jump keep their labels**, whatever the colours of
the strands.  A row other than the row of the `O` that is met after the column `i` has, after
the column, the label it had before the column. -/
theorem strandIncl_mulVec_colTimeMat_mulVec_of_ne (c : Fin G.braidStrands → Rˣ) (i : Fin n)
    (v : Fin G.braidStrands → R) {r : Fin n} (hr : r ∈ G.rowsBefore (i + 1))
    (hO : r ≠ G.O i) :
    (G.strandIncl R (i + 1)).mulVec ((colTimeMat (G.columnWord i) c).mulVec v) r =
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
    obtain ⟨sh1, sh2⟩ := colTimeMat_up_mulVec c hk v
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
    obtain ⟨sh1, sh2⟩ := colTimeMat_down_mulVec c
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
theorem strandIncl_mulVec_colTimeMat_mulVec {u : Fin n → Rˣ}
    (hu : ∀ i, u (G.X i) = u (G.O i)) (i : Fin n) (v : Fin G.braidStrands → R) (r : Fin n) :
    (G.strandIncl R (i + 1)).mulVec
        ((colTimeMat (G.columnWord i) (G.strandColour u i)).mulVec v) r =
      if r ∈ G.rowsBefore (i + 1) then
        (Matrix.diagonal (G.jumpDiag R i) +
          Matrix.vecMulVec (G.jumpCol R i) (G.colouredJumpRow u i)).mulVec
            ((G.strandIncl R i).mulVec v) r
      else 0 := by
  have hi : (i : ℕ) ≤ n := i.isLt.le
  have hi' : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  by_cases hr : r ∈ G.rowsBefore (i + 1)
  · rw [if_pos hr, jumpDiag_add_vecMulVec_mulVec]
    by_cases hO : r = G.O i
    · subst hO
      rw [if_pos rfl]
      set w := (G.strandIncl R (i + 1)).mulVec
        ((colTimeMat (G.columnWord i) (G.strandColour u i)).mulVec v) with hw
      set z := (G.strandIncl R i).mulVec v with hz
      have e1 : G.colouredStrandVec u (i + 1) ⬝ᵥ w =
          colFixedVec (G.strandColour u i) ⬝ᵥ v := by
        rw [hw, Matrix.dotProduct_mulVec, G.colouredStrandVec_vecMul_strandIncl u hi',
          Matrix.dotProduct_mulVec, G.strandColour_succ hu i, colFixedVec_vecMul_colTimeMat]
      have e2 : G.colouredStrandVec u i ⬝ᵥ z = colFixedVec (G.strandColour u i) ⬝ᵥ v := by
        rw [hz, Matrix.dotProduct_mulVec, G.colouredStrandVec_vecMul_strandIncl u hi]
      have e3 : ∀ s ∈ Finset.univ.erase (G.O i),
          G.colouredStrandVec u (i + 1) s * w s = G.colouredStrandVec u (i + 1) s * z s := by
        intro s hs
        by_cases hs' : s ∈ G.rowsBefore (i + 1)
        · rw [hw, hz, G.strandIncl_mulVec_colTimeMat_mulVec_of_ne _ i v hs'
            (Finset.ne_of_mem_erase hs)]
        · simp [colouredStrandVec, hs']
      have e4 : z (G.O i) = 0 := G.strandIncl_mulVec_of_notMem (G.O_notMem_rowsBefore i) v
      have e5 : G.colouredStrandVec u (i + 1) (G.O i) =
          (G.colouredWeight u (i + 1) (G.O i) : R) := by
        simp [colouredStrandVec, G.O_mem_rowsBefore_succ i]
      have e6 : G.colouredStrandVec u (i + 1) ⬝ᵥ z =
          G.colouredStrandVec u (i + 1) ⬝ᵥ w -
            (G.colouredWeight u (i + 1) (G.O i) : R) * w (G.O i) := by
        simp only [dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (G.O i)),
          ← Finset.add_sum_erase (Finset.univ)
            (fun s => G.colouredStrandVec u (i + 1) s * w s) (Finset.mem_univ (G.O i)),
          Finset.sum_congr rfl e3, e4, e5]
        ring
      have e7 : G.colouredJumpRow u i ⬝ᵥ z = z (G.O i) -
          (((G.colouredWeight u (i + 1) (G.O i))⁻¹ : Rˣ) : R) *
            (G.colouredStrandVec u (i + 1) ⬝ᵥ z - G.colouredStrandVec u i ⬝ᵥ z) := by
        simp only [dotProduct, colouredJumpRow, dif_pos i.isLt, Fin.eta, colouredJumpMatrix,
          Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_sub, Finset.mul_sum, mul_assoc]
      have e8 : (((G.colouredWeight u (i + 1) (G.O i))⁻¹ : Rˣ) : R) *
          (G.colouredWeight u (i + 1) (G.O i) : R) = 1 := Units.inv_mul _
      rw [e7, e6, e1, e2, e4]
      linear_combination (-w (G.O i)) * e8
    · rw [if_neg hO]
      exact G.strandIncl_mulVec_colTimeMat_mulVec_of_ne _ i v hr hO
  · rw [if_neg hr]
    exact G.strandIncl_mulVec_of_notMem hr _

/-- The update of the labels across the column `i` gives, in the rows met after the column,
the same result when the labels of the rows that are not met before the column are replaced
by `0`. -/
theorem colouredJumpUpdate_mulVec_ite (u : Fin n → Rˣ) (i : Fin n) (y : Fin n → R) {r : Fin n}
    (hr : r ∈ G.rowsBefore (i + 1)) :
    (Matrix.diagonal (G.jumpDiag R i) +
      Matrix.vecMulVec (G.jumpCol R i) (G.colouredJumpRow u i)).mulVec
        (fun s => if s ∈ G.rowsBefore i then y s else 0) r =
    (Matrix.diagonal (G.jumpDiag R i) +
      Matrix.vecMulVec (G.jumpCol R i) (G.colouredJumpRow u i)).mulVec y r := by
  rw [jumpDiag_add_vecMulVec_mulVec, jumpDiag_add_vecMulVec_mulVec]
  by_cases hO : r = G.O i
  · rw [if_pos hO, if_pos hO]
    refine Finset.sum_congr rfl fun s _ => ?_
    beta_reduce
    by_cases hs : s ∈ G.rowsBefore i
    · rw [if_pos hs]
    · rw [if_neg hs, G.colouredJumpRow_of_notMem u i hs, zero_mul, zero_mul]
  · rw [if_neg hO, if_neg hO]
    have hX : r ≠ G.X i := fun h => G.X_notMem_rowsBefore_succ i (h ▸ hr)
    rw [if_pos ((G.mem_rowsBefore_succ_iff i hX hO).1 hr)]

/-- **The labels of the rows after `k` columns.**  Reading the first `k` columns of the braid
word acts on the labels of the rows met after these columns as the product of the rank-one
updates of these columns. -/
theorem strandIncl_mulVec_colTimeMat_prefixWord {u : Fin n → Rˣ}
    (hu : ∀ i, u (G.X i) = u (G.O i)) {k : ℕ} (hk : k ≤ n) (v : Fin G.braidStrands → R)
    (r : Fin n) :
    (G.strandIncl R k).mulVec ((colTimeMat (G.prefixWord k) (G.strandColour u 0)).mulVec v) r =
      if r ∈ G.rowsBefore k then
        (Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u) k).mulVec
          ((G.strandIncl R 0).mulVec v) r
      else 0 := by
  induction k generalizing r with
  | zero =>
    have h : G.prefixWord 0 = [] := rfl
    rw [h, colTimeMat_nil, Matrix.one_mulVec, Matrix.updateProd, Matrix.one_mulVec]
    split_ifs with hr
    · rfl
    · exact G.strandIncl_mulVec_of_notMem hr v
  | succ k ih =>
    have hk' : k < n := hk
    have h1 := G.strandIncl_mulVec_colTimeMat_mulVec hu ⟨k, hk'⟩
      ((colTimeMat (G.prefixWord k) (G.strandColour u 0)).mulVec v) r
    have h2 : (G.strandIncl R k).mulVec
        ((colTimeMat (G.prefixWord k) (G.strandColour u 0)).mulVec v) =
        fun s => if s ∈ G.rowsBefore k then
          (Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u) k).mulVec
            ((G.strandIncl R 0).mulVec v) s
        else 0 := funext fun s => ih hk'.le s
    simp only at h1
    rw [G.prefixWord_succ hk', colTimeMat_append, ← G.strandColour_prefixWord hu hk'.le,
      ← Matrix.mulVec_mulVec, h1, h2]
    by_cases hr : r ∈ G.rowsBefore (k + 1)
    · rw [if_pos hr, if_pos hr]
      have h3 := G.colouredJumpUpdate_mulVec_ite u ⟨k, hk'⟩
        ((Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u) k).mulVec
          ((G.strandIncl R 0).mulVec v)) (r := r) hr
      simp only at h3
      rw [h3, Matrix.updateProd, ← Matrix.mulVec_mulVec]
    · rw [if_neg hr, if_neg hr]

/-- **The braid word acts by a product of rank-one updates.**  In the labels of the rows met
before the first column, the braid word of the diagram acts as the product of the rank-one
updates of all the columns. -/
theorem strandIncl_mul_colTimeMat_braidWord {u : Fin n → Rˣ}
    (hu : ∀ i, u (G.X i) = u (G.O i)) :
    G.strandIncl R 0 * colTimeMat G.braidWord (G.strandColour u 0) =
      (Matrix.diagonal fun r => if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
        Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u) n *
          G.strandIncl R 0 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  funext r
  have h := G.strandIncl_mulVec_colTimeMat_prefixWord hu le_rfl v r
  rw [G.strandIncl_grid, G.prefixWord_grid, G.rowsBefore_grid] at h
  rw [← Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-! ### The determinant -/

/-- The coefficient of the label of the row of the `O` of the column `i` in the new label
made by the column `a`. -/
theorem colouredJumpRow_apply_O (u : Fin n → Rˣ) (a i : Fin n) :
    G.colouredJumpRow u a (G.O i) = (if i = a then 1 else 0) -
      (((G.colouredWeight u (a + 1) (G.O a))⁻¹ : Rˣ) : R) *
        G.colouredJumpMatrix u a (G.O i) := by
  simp only [colouredJumpRow, dif_pos a.isLt, Fin.eta, G.O.injective.eq_iff]

/-- The new label made by the column `a` does not depend on the label of the row of the `O`
of a later column, unless that row is met before the first column. -/
theorem colouredJumpRow_apply_O_eq_zero (u : Fin n → Rˣ) {a i : Fin n} (hai : a ≤ i)
    (hi : G.O i ∉ G.rowsBefore 0) : G.colouredJumpRow u a (G.O i) = 0 := by
  refine G.colouredJumpRow_of_notMem u a fun h => hi (G.mem_rowsBefore_zero_of_le h ?_)
  rw [Equiv.symm_apply_apply]
  exact hai

/-- **The coloured jump matrix and the coloured Burau matrix.**  For a grid diagram `G` of grid
number `k + 1` whose rows carry colours, the rows of the `X` and of the `O` of every column
having the same colour: the principal minor of one minus the matrix by which the braid word
acts on the labels of the strands, without the row and the column of the position `q` of the
row of the last `O`, is the minor of the coloured jump matrix without its last row and the
column of the last `O`, divided by the weights of the rows of the `O` of the other columns. -/
theorem det_updateRow_one_sub_colTimeMat {k : ℕ} (G : Diagram (k + 1))
    {u : Fin (k + 1) → Rˣ} (hu : ∀ i, u (G.X i) = u (G.O i)) (q : Fin G.braidStrands)
    (hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last k))) :
    ((1 - colTimeMat G.braidWord (G.strandColour u 0)).updateRow q (Pi.single q 1)).det =
      (∏ a : Fin k, (((G.colouredWeight u ((a.castSucc : Fin (k + 1)) + 1)
        (G.O a.castSucc))⁻¹ : Rˣ) : R)) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det := by
  -- the row of the last `O`, and the position of its strand before the first column
  have h₀ : G.O (Fin.last k) ∈ G.rowsBefore 0 := G.O_last_mem_rowsBefore_zero
  have hqdef : q = ⟨G.rankBefore 0 (G.O (Fin.last k)), G.rankBefore_lt (Nat.zero_le _) h₀⟩ :=
    Fin.ext hq
  set ι := G.strandIncl R 0 with hι
  set P := Matrix.updateProd (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u) (k + 1) with hP
  set M := colTimeMat G.braidWord (G.strandColour u 0) with hM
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
  rw [← hqdef] at hι3
  have hG := G.strandIncl_mul_colTimeMat_braidWord (R := R) hu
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
    (G.colouredJumpRow u) (G.updateDiag_jumpDiag_eq_zero (R := R))
    (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) ι
  -- the matrix of the triangular system
  have hF : (1 - Matrix.updateLower (k + 1) (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u) -
      Matrix.updateInit (k + 1) (G.jumpDiag R) (G.colouredJumpRow u) * ι *
        (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) *
        Matrix.updateWrite (k + 1) (G.jumpDiag R) (G.jumpCol R)) =
      Matrix.of fun a i : Fin (k + 1) => if i = Fin.last k then (if a = Fin.last k then 1 else 0)
        else (((G.colouredWeight u (a + 1) (G.O a))⁻¹ : Rˣ) : R) *
          G.colouredJumpMatrix u a (G.O i) := by
    have hVW : Matrix.updateInit (k + 1) (G.jumpDiag R) (G.colouredJumpRow u) * ι *
        (ι.transpose * Matrix.diagonal fun r => if r = G.O (Fin.last k) then (0 : R) else 1) =
        Matrix.updateInit (k + 1) (G.jumpDiag R) (G.colouredJumpRow u) *
          Matrix.diagonal fun r => (if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
            (if r = G.O (Fin.last k) then 0 else 1) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ι, hι2, Matrix.diagonal_mul_diagonal]
    rw [hVW]
    ext a i
    have hsum : (Matrix.updateInit (k + 1) (G.jumpDiag R) (G.colouredJumpRow u) *
        (Matrix.diagonal fun r => (if r ∈ G.rowsBefore 0 then (1 : R) else 0) *
            (if r = G.O (Fin.last k) then 0 else 1)) *
        Matrix.updateWrite (k + 1) (G.jumpDiag R) (G.jumpCol R)) a i =
        G.colouredJumpRow u a (G.O i) * (if (i : ℕ) < (a : ℕ) then 0 else 1) *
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
    have hlow : Matrix.updateLower (k + 1) (G.jumpDiag R) (G.jumpCol R) (G.colouredJumpRow u)
        a i = if i < a then G.colouredJumpRow u a (G.O i) else 0 := by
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
    have hrow := G.colouredJumpRow_apply_O u a i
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
        · have h0 := G.colouredJumpRow_apply_O_eq_zero u (not_lt.1 hia) hmem
          simp only [hmem, ↓reduceIte, mul_zero, sub_zero]
          rw [h0] at hrow
          linear_combination (-1 : R) * hrow
  -- the determinant of that matrix
  have hH : (Matrix.of fun a i : Fin (k + 1) =>
      if i = Fin.last k then (if a = Fin.last k then (1 : R) else 0)
        else (((G.colouredWeight u (a + 1) (G.O a))⁻¹ : Rˣ) : R) *
          G.colouredJumpMatrix u a (G.O i)).det =
      (∏ a : Fin k, (((G.colouredWeight u ((a.castSucc : Fin (k + 1)) + 1)
        (G.O a.castSucc))⁻¹ : Rˣ) : R)) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det := by
    rw [← Matrix.det_transpose]
    have h1 : (Matrix.of fun a i : Fin (k + 1) =>
        if i = Fin.last k then (if a = Fin.last k then (1 : R) else 0)
          else (((G.colouredWeight u (a + 1) (G.O a))⁻¹ : Rˣ) : R) *
            G.colouredJumpMatrix u a (G.O i)).transpose =
        (Matrix.of fun a i : Fin (k + 1) =>
          if i = Fin.last k then (if a = Fin.last k then (1 : R) else 0)
            else (((G.colouredWeight u (a + 1) (G.O a))⁻¹ : Rˣ) : R) *
              G.colouredJumpMatrix u a (G.O i)).transpose.updateRow (Fin.last k)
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
  rw [hB, hD, hE, hF, hH]

/-- **The determinant of the matrix of the weights and the coloured Burau matrix.**  For a grid
diagram `G` of grid number `k + 1` whose rows carry colours `u`, the rows of the `X` and of the
`O` of every column having the same colour: the determinant of the matrix of the weights of all
points of the grid, times `u - 1` for the colour `u` of the row of the last `O`, is the sign of
the permutation `G.O`, times the product of the `u j - 1` over all rows, times the weights of
the rows of the `O` of all columns but the last, times the principal minor of one minus the
coloured Burau matrix of the reversed braid word, without the row and the column of the
position `q` of the row of the last `O`. -/
theorem det_colouredWeight_eq {k : ℕ} (G : Diagram (k + 1)) {u : Fin (k + 1) → Rˣ}
    (hu : ∀ i, u (G.X i) = u (G.O i)) (q : Fin G.braidStrands)
    (hq : (q : ℕ) = G.rankBefore 0 (G.O (Fin.last k))) :
    ((u (G.O (Fin.last k)) : R) - 1) *
        (Matrix.of fun i j : Fin (k + 1) => (G.colouredWeight u i j : R)).det =
      ((Equiv.Perm.sign G.O : ℤˣ) : ℤ) • ((∏ j : Fin (k + 1), ((u j : R) - 1)) *
        (∏ a : Fin k, (G.colouredWeight u ((a.castSucc : Fin (k + 1)) + 1)
          (G.O a.castSucc) : R)) *
        ((1 - colBurau G.braidWord.reverse (G.strandColour u 0)).updateRow q
          (Pi.single q 1)).det) := by
  have hΘ : colBurau G.braidWord.reverse (G.strandColour u 0) =
      colTimeMat G.braidWord (G.strandColour u 0) := by
    rw [colTimeMat_eq_colBurau_reverse, G.strandColour_comp_strandPerm_inv hu]
  have h1 := G.det_colouredWeight (R := R) u
  have h2 := G.det_submatrix_colouredJumpMatrix_O (R := R) hu
  have h3 := G.det_updateRow_one_sub_colTimeMat (R := R) hu q hq
  have hprod : (∏ a : Fin k, (G.colouredWeight u ((a.castSucc : Fin (k + 1)) + 1)
      (G.O a.castSucc) : R)) * (∏ a : Fin k, (((G.colouredWeight u
        ((a.castSucc : Fin (k + 1)) + 1) (G.O a.castSucc))⁻¹ : Rˣ) : R)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => Units.mul_inv _
  rw [hΘ, h3, h1, Fin.prod_univ_castSucc]
  rcases Int.units_eq_one_or (Equiv.Perm.sign G.O) with h | h
  · rw [h] at h2 ⊢
    simp only [Units.val_one, one_smul] at h2 ⊢
    linear_combination (-(∏ j : Fin k, ((u j.castSucc : R) - 1))) * h2 -
      (∏ j : Fin k, ((u j.castSucc : R) - 1)) * ((u (Fin.last k) : R) - 1) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det * hprod
  · rw [h] at h2 ⊢
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul] at h2 ⊢
    linear_combination (∏ j : Fin k, ((u j.castSucc : R) - 1)) * h2 +
      (∏ j : Fin k, ((u j.castSucc : R) - 1)) * ((u (Fin.last k) : R) - 1) *
        ((G.colouredJumpMatrix u).submatrix Fin.castSucc (G.O ∘ Fin.castSucc)).det * hprod

end Diagram

end Grid
