import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.Young.AddColumn

/-!
# Young diagrams modulo full columns

The simple objects of a tensor category with the fusion rules of `SL_n` are labelled by the
Young diagrams with at most `n` rows, two diagrams labelling the same object exactly when they
differ by columns of length `n`. This file holds the combinatorics of that identification.

* `YoungDiagram.addColumn` (of `Canon/Lemmas/Young/AddColumn.lean`): a cell added to each of
  the rows `0, …, n - 1`; for a diagram with at most `n` rows, a column of length `n` added
  (`YoungDiagram.mk_zero_mem_addColumn`, `YoungDiagram.mk_succ_mem_addColumn`).
* `YoungDiagram.dropColumns`: the first columns removed.
* `YoungDiagram.reduce`: all columns of length at least `n` removed; the result has fewer than
  `n` rows (`YoungDiagram.colLen_zero_reduce_lt`), is unchanged by adding a column of length `n`
  (`YoungDiagram.reduce_addColumn`), and is the diagram itself when that has fewer than `n` rows.
* `KazhdanWenzl.ReducedDiagram`: the Young diagrams with fewer than `n` rows.
* `KazhdanWenzl.YDn.addColumn`, `KazhdanWenzl.YDn.red`, `KazhdanWenzl.ReducedDiagram.toYDn`: the
  same operations on the labels of the levels.
-/

namespace YoungDiagram

/-- The number `r` with `(i, j) ∈ μ ↔ j < r` for all `j` is the length of row `i`. -/
theorem rowLen_eq_of_forall_mem_iff {μ : YoungDiagram} {i r : ℕ}
    (h : ∀ j, (i, j) ∈ μ ↔ j < r) : μ.rowLen i = r := by
  refine le_antisymm (rowLen_le_iff.2 fun hmem => ?_) (Nat.le_of_not_lt fun hlt => ?_)
  · exact lt_irrefl r ((h r).1 hmem)
  · exact lt_irrefl (μ.rowLen i) (mem_iff_lt_rowLen.1 ((h (μ.rowLen i)).2 hlt))

/-- For a diagram `μ` with at most `n` rows, the first cell of row `i` lies in `μ.addColumn n`
exactly for `i < n`. -/
theorem mk_zero_mem_addColumn {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) {i : ℕ} :
    (i, 0) ∈ μ.addColumn n ↔ i < n := by
  simp [mem_addColumn_iff_of_colLen_zero_le h]

/-- For a diagram `μ` with at most `n` rows, the cell `(i, j + 1)` lies in `μ.addColumn n`
exactly when `i < n` and `(i, j)` lies in `μ`. -/
theorem mk_succ_mem_addColumn {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) {i j : ℕ} :
    (i, j + 1) ∈ μ.addColumn n ↔ i < n ∧ (i, j) ∈ μ := by
  simp [mem_addColumn_iff_of_colLen_zero_le h]

/-- The Young diagram `μ` with its first `c` columns removed. -/
def dropColumns (c : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filter fun p => (p.1, p.2 + c) ∈ μ
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle h
    rw [Finset.mem_coe, Finset.mem_filter, mem_cells] at h ⊢
    dsimp only at h ⊢
    obtain ⟨hi', hj'⟩ := Prod.mk_le_mk.1 hle
    exact ⟨μ.up_left_mem hi' hj' h.1, μ.up_left_mem hi' (by omega) h.2⟩

/-- A cell lies in `μ.dropColumns c` when the cell `c` places to its right lies in `μ`. -/
theorem mem_dropColumns {c : ℕ} {μ : YoungDiagram} {p : ℕ × ℕ} :
    p ∈ μ.dropColumns c ↔ (p.1, p.2 + c) ∈ μ := by
  rw [← mem_cells]
  simp only [dropColumns, Finset.mem_filter, mem_cells]
  exact ⟨fun h => h.2, fun h => ⟨μ.up_left_mem le_rfl (Nat.le_add_right _ _) h, h⟩⟩

/-- The rows of `μ.dropColumns c` are those of `μ` shortened by `c`. -/
theorem rowLen_dropColumns (c : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (μ.dropColumns c).rowLen i = μ.rowLen i - c := by
  refine rowLen_eq_of_forall_mem_iff fun j => ?_
  rw [mem_dropColumns, mem_iff_lt_rowLen]
  dsimp only
  omega

/-- Removing no column does not change the diagram. -/
@[simp]
theorem dropColumns_zero (μ : YoungDiagram) : μ.dropColumns 0 = μ := by
  ext p
  rw [mem_cells, mem_cells, mem_dropColumns, Nat.add_zero]

/-- Removing columns in two steps removes the sum of the two numbers of columns. -/
theorem dropColumns_dropColumns (c d : ℕ) (μ : YoungDiagram) :
    (μ.dropColumns c).dropColumns d = μ.dropColumns (d + c) := by
  ext p
  rw [mem_cells, mem_cells, mem_dropColumns, mem_dropColumns, mem_dropColumns, Nat.add_assoc]

/-- The first column of `μ.dropColumns c` is at most as long as that of `μ`. -/
theorem colLen_zero_dropColumns_le (c : ℕ) (μ : YoungDiagram) :
    (μ.dropColumns c).colLen 0 ≤ μ.colLen 0 := by
  rw [colLen_le_iff, mem_dropColumns]
  exact fun h => lt_irrefl _ (mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) h))

/-- Removing the first column of a diagram with at most `n` rows to which a column of length
`n` was added gives the diagram back. -/
theorem dropColumns_one_addColumn {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) :
    (μ.addColumn n).dropColumns 1 = μ := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_dropColumns, mk_succ_mem_addColumn h]
  exact ⟨fun hi => hi.2, fun hi =>
    ⟨lt_of_lt_of_le (mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) hi)) h, hi⟩⟩

/-- A diagram whose first column has length `n` is the diagram without that column, with a
column of length `n` added. -/
theorem addColumn_dropColumns_one {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 = n) :
    (μ.dropColumns 1).addColumn n = μ := by
  have hle : (μ.dropColumns 1).colLen 0 ≤ n := (colLen_zero_dropColumns_le 1 μ).trans h.le
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells]
  cases j with
  | zero => rw [mk_zero_mem_addColumn hle, mem_iff_lt_colLen, h]
  | succ j =>
    rw [mk_succ_mem_addColumn hle, mem_dropColumns]
    exact ⟨fun hi => hi.2, fun hi =>
      ⟨h ▸ mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le _) hi), hi⟩⟩

/-- The Young diagram `μ` with its columns of length at least `n` removed. -/
def reduce (n : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  μ.dropColumns (μ.rowLen (n - 1))

/-- For `n` positive, the diagram `μ.reduce n` has fewer than `n` rows. -/
theorem colLen_zero_reduce_lt {n : ℕ} (hn : 0 < n) (μ : YoungDiagram) :
    (μ.reduce n).colLen 0 < n := by
  have h : (μ.reduce n).colLen 0 ≤ n - 1 := by
    rw [colLen_le_iff, reduce, mem_dropColumns, mem_iff_lt_rowLen]
    dsimp only
    omega
  omega

/-- A diagram with fewer than `n` rows has no column of length `n` to remove. -/
theorem reduce_eq_self {n : ℕ} {μ : YoungDiagram} (h : μ.colLen 0 < n) : μ.reduce n = μ := by
  have h0 : μ.rowLen (n - 1) = 0 :=
    rowLen_eq_zero fun hmem => by
      have := mem_iff_lt_colLen.1 hmem
      omega
  rw [reduce, h0, dropColumns_zero]

/-- Adding a column of length `n` to a diagram with at most `n` rows does not change the
diagram with the columns of length `n` removed. -/
theorem reduce_addColumn {n : ℕ} (hn : 0 < n) {μ : YoungDiagram} (h : μ.colLen 0 ≤ n) :
    (μ.addColumn n).reduce n = μ.reduce n := by
  rw [reduce, rowLen_addColumn, if_pos (by omega : n - 1 < n), ← dropColumns_dropColumns,
    dropColumns_one_addColumn h, reduce]

end YoungDiagram

namespace KazhdanWenzl

/-- The Young diagrams with fewer than `n` rows: the labels of the simple objects of a tensor
category with the fusion rules of `SL_n`. -/
def ReducedDiagram (n : ℕ) : Type :=
  {l : YoungDiagram // l.colLen 0 < n}

namespace YDn

variable {n m : ℕ}

/-- The label of level `m + n` obtained from a label of level `m` by adding a column of length
`n`. -/
def addColumn (l : YDn n m) : YDn n (m + n) :=
  ⟨l.1.addColumn n, by rw [YoungDiagram.card_addColumn, l.2.1],
    (YoungDiagram.colLen_zero_addColumn l.2.2).le⟩

/-- The diagram of `l.addColumn` is the diagram of `l` with a column of length `n` added. -/
@[simp]
theorem val_addColumn (l : YDn n m) : l.addColumn.1 = l.1.addColumn n :=
  rfl

/-- The reduced diagram of a label: the diagram with its columns of length `n` removed. -/
def red [NeZero n] (l : YDn n m) : ReducedDiagram n :=
  ⟨l.1.reduce n, YoungDiagram.colLen_zero_reduce_lt (Nat.pos_of_ne_zero (NeZero.ne n)) l.1⟩

/-- The diagram of `l.red` is the diagram of `l` with its columns of length `n` removed. -/
@[simp]
theorem val_red [NeZero n] (l : YDn n m) : l.red.1 = l.1.reduce n :=
  rfl

/-- Labels, possibly of different levels, with the same diagram have the same reduced
diagram. -/
theorem red_eq_of_val_eq [NeZero n] {m' : ℕ} {l : YDn n m} {l' : YDn n m'} (h : l.1 = l'.1) :
    l.red = l'.red :=
  Subtype.ext (by rw [val_red, val_red, h])

/-- Adding a column of length `n` does not change the reduced diagram. -/
@[simp]
theorem red_addColumn [NeZero n] (l : YDn n m) : l.addColumn.red = l.red :=
  Subtype.ext (YoungDiagram.reduce_addColumn (Nat.pos_of_ne_zero (NeZero.ne n)) l.2.2)

end YDn

namespace ReducedDiagram

variable {n : ℕ}

/-- A Young diagram with fewer than `n` rows as a label of the level of its number of
cells. -/
def toYDn (l : ReducedDiagram n) : YDn n l.1.card :=
  ⟨l.1, rfl, l.2.le⟩

/-- The diagram of the label of a reduced diagram is that diagram. -/
@[simp]
theorem val_toYDn (l : ReducedDiagram n) : l.toYDn.1 = l.1 :=
  rfl

/-- The reduced diagram of the label of a reduced diagram is that diagram. -/
@[simp]
theorem red_toYDn [NeZero n] (l : ReducedDiagram n) : l.toYDn.red = l :=
  Subtype.ext (YoungDiagram.reduce_eq_self l.2)

end ReducedDiagram

namespace YDn

variable {n m : ℕ}

/-- A label of positive row `n - 1` is a label with a column of length `n` added: its diagram
is that of `l'.addColumn` for the label `l'` of the diagram without its first column. -/
theorem exists_addColumn_eq [NeZero n] (l : YDn n m) (h : 0 < l.1.rowLen (n - 1)) :
    ∃ (m' : ℕ) (l' : YDn n m'), m = m' + n ∧ l'.addColumn.1 = l.1 ∧
      l'.1.rowLen (n - 1) + 1 = l.1.rowLen (n - 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcol : l.1.colLen 0 = n := by
    have h1 : n - 1 < l.1.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    have h2 := l.2.2
    omega
  have hadd : (l.1.dropColumns 1).addColumn n = l.1 := YoungDiagram.addColumn_dropColumns_one hcol
  have hle : (l.1.dropColumns 1).colLen 0 ≤ n :=
    (YoungDiagram.colLen_zero_dropColumns_le 1 l.1).trans l.2.2
  refine ⟨(l.1.dropColumns 1).card, ⟨l.1.dropColumns 1, rfl, hle⟩, ?_, hadd, ?_⟩
  · rw [← YoungDiagram.card_addColumn, hadd, l.2.1]
  · change (l.1.dropColumns 1).rowLen (n - 1) + 1 = _
    rw [YoungDiagram.rowLen_dropColumns]
    omega

end YDn

end KazhdanWenzl
