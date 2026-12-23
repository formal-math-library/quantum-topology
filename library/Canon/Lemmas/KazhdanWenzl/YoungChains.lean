/-
The chains of columns and of rows among the Young diagrams with at most `n` rows.
-/
import Canon.Lemmas.KazhdanWenzl.PieriLadder
import Canon.Lemmas.Young.Covers

/-!
# The column chain and the row chain of Young diagrams

Among the Young diagrams with at most `n` rows (`KazhdanWenzl.YDn n m`, with inclusion as the
relation between consecutive levels) there are two chains of labels in the sense of
`KazhdanWenzl.PieriSystem.LabelChain`:

* `KazhdanWenzl.YDn.colChain n hn`: the columns `(1^j)`, `j ≤ n`, with the other successors
  `(2, 1^(j-1))`; it stops at the level `n`.
* `KazhdanWenzl.YDn.rowChain n hn`: the rows `(j)`, with the other successors `(j, 1)`; it
  never stops.

The two chains share their first label, and the second label of each is the other successor
of the first label of the other (`rowChain_c_one`, `rowChain_c_two`). The
diagrams `(2, 1)`, `(3, 1)` and `(2, 1, 1)` are neither rows nor columns
(`colChain_c_ne`, `rowChain_c_ne`).
-/

namespace KazhdanWenzl

open YoungDiagram

/-- The column with `j` cells. -/
def colDiagram (j : ℕ) : YoungDiagram where
  cells := Finset.range j ×ˢ {0}
  isLowerSet := fun a b hba ha => by
    simp only [Finset.coe_product, Finset.coe_range, Finset.coe_singleton, Set.mem_prod,
      Set.mem_Iio, Set.mem_singleton_iff] at ha ⊢
    have h1 := (Prod.le_def.1 hba).1
    have h2 := (Prod.le_def.1 hba).2
    omega

theorem mem_colDiagram {j : ℕ} {x : ℕ × ℕ} : x ∈ colDiagram j ↔ x.2 = 0 ∧ x.1 < j := by
  obtain ⟨a, b⟩ := x
  rw [← mem_cells]
  simp only [colDiagram, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
  tauto

theorem card_colDiagram (j : ℕ) : (colDiagram j).card = j := by
  simp [colDiagram, YoungDiagram.card]

/-- The diagram `(2, 1^j)`: the column with `j + 1` cells and one more cell in the first
row. -/
def colHook (j : ℕ) : YoungDiagram where
  cells := insert (0, 1) (Finset.range (j + 1) ×ˢ {0})
  isLowerSet := fun a b hba ha => by
    simp only [Finset.coe_insert, Finset.coe_product, Finset.coe_range, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_prod, Set.mem_Iio, Set.mem_singleton_iff, Prod.ext_iff] at ha ⊢
    have h1 := (Prod.le_def.1 hba).1
    have h2 := (Prod.le_def.1 hba).2
    omega

theorem mem_colHook {j : ℕ} {x : ℕ × ℕ} :
    x ∈ colHook j ↔ (x.2 = 0 ∧ x.1 < j + 1) ∨ x = (0, 1) := by
  obtain ⟨a, b⟩ := x
  rw [← mem_cells]
  simp only [colHook, Finset.mem_insert, Finset.mem_product, Finset.mem_range,
    Finset.mem_singleton]
  tauto

theorem card_colHook (j : ℕ) : (colHook j).card = j + 2 := by
  have h : ((0, 1) : ℕ × ℕ) ∉ Finset.range (j + 1) ×ˢ ({0} : Finset ℕ) := by simp
  rw [YoungDiagram.card, colHook, Finset.card_insert_of_notMem h]
  simp

theorem colDiagram_le_succ (j : ℕ) : colDiagram j ≤ colDiagram (j + 1) := fun x hx => by
  rw [mem_colDiagram] at hx ⊢
  omega

theorem colDiagram_le_colHook (j : ℕ) : colDiagram (j + 1) ≤ colHook j := fun x hx => by
  rw [mem_colDiagram] at hx
  rw [mem_colHook]
  exact Or.inl hx

/-- A diagram with `j` cells inside the column with `j + 1` cells is the column with `j`
cells. -/
theorem eq_colDiagram_of_le {μ : YoungDiagram} {j : ℕ} (h : μ ≤ colDiagram (j + 1))
    (hc : μ.card = j) : μ = colDiagram j := by
  refine (eq_of_le_of_card_le (fun x hx => ?_) (by rw [hc, card_colDiagram])).symm
  rw [mem_colDiagram] at hx
  obtain ⟨a, b⟩ := x
  obtain ⟨rfl, ha⟩ : b = 0 ∧ a < j := hx
  by_contra hmem
  -- otherwise the diagram lies inside the column with `a` cells
  have hle : μ ≤ colDiagram a := fun y hy => by
    have hy' := h hy
    rw [mem_colDiagram] at hy' ⊢
    refine ⟨hy'.1, ?_⟩
    by_contra hlt
    apply hmem
    obtain ⟨c, d⟩ := y
    obtain rfl : d = 0 := hy'.1
    exact μ.up_left_mem (Nat.le_of_not_lt hlt) le_rfl hy
  have hcard := Finset.card_le_card (cells_subset_iff.2 hle)
  rw [show (colDiagram a).cells.card = a from card_colDiagram a,
    show μ.cells.card = j from hc] at hcard
  omega

/-- A diagram with `j + 2` cells containing the column with `j + 1` cells is the column with
`j + 2` cells or the diagram `(2, 1^j)`. -/
theorem eq_of_colDiagram_le {μ : YoungDiagram} {j : ℕ} (h : colDiagram (j + 1) ≤ μ)
    (hc : μ.card = j + 2) : μ = colDiagram (j + 2) ∨ μ = colHook j := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ μ.cells, x ∉ (colDiagram (j + 1)).cells :=
    Finset.exists_mem_notMem_of_card_lt_card (by
      rw [show (colDiagram (j + 1)).cells.card = j + 1 from card_colDiagram (j + 1),
        show μ.cells.card = j + 2 from hc]
      omega)
  rw [mem_cells] at hx hx'
  rw [mem_colDiagram] at hx'
  obtain ⟨a, b⟩ := x
  by_cases hb : b = 0
  · subst hb
    have ha : j + 1 ≤ a := by
      by_contra hlt
      exact hx' ⟨rfl, by omega⟩
    left
    refine (eq_of_le_of_card_le (fun y hy => ?_) (by rw [hc, card_colDiagram])).symm
    rw [mem_colDiagram] at hy
    obtain ⟨c, d⟩ := y
    obtain ⟨rfl, hc'⟩ : d = 0 ∧ c < j + 2 := hy
    exact μ.up_left_mem (by omega) le_rfl hx
  · right
    refine (eq_of_le_of_card_le (fun y hy => ?_) (by rw [hc, card_colHook])).symm
    rw [mem_colHook] at hy
    rcases hy with hy | rfl
    · exact h (by rw [mem_colDiagram]; exact hy)
    · exact μ.up_left_mem (Nat.zero_le a) (by omega) hx

/-- A diagram with one cell is the column with one cell. -/
theorem eq_colDiagram_one {μ : YoungDiagram} (hc : μ.card = 1) : μ = colDiagram 1 := by
  obtain ⟨x, hx⟩ : μ.cells.Nonempty := Finset.card_pos.1 (by
    rw [show μ.cells.card = 1 from hc]
    exact Nat.one_pos)
  rw [mem_cells] at hx
  refine (eq_of_le_of_card_le (fun y hy => ?_) (by rw [hc, card_colDiagram])).symm
  rw [mem_colDiagram] at hy
  obtain ⟨c, d⟩ := y
  obtain ⟨rfl, hc'⟩ : d = 0 ∧ c < 1 := hy
  obtain rfl : c = 0 := by omega
  exact μ.up_left_mem (Nat.zero_le x.1) (Nat.zero_le x.2) hx

/-- The row with `j` cells. -/
def rowDiagram (j : ℕ) : YoungDiagram :=
  (colDiagram j).transpose

theorem mem_rowDiagram {j : ℕ} {x : ℕ × ℕ} : x ∈ rowDiagram j ↔ x.1 = 0 ∧ x.2 < j := by
  rw [rowDiagram, mem_transpose, mem_colDiagram]
  rfl

theorem card_rowDiagram (j : ℕ) : (rowDiagram j).card = j := by
  rw [rowDiagram, card_transpose, card_colDiagram]

/-- The diagram `(j + 1, 1)`: the row with `j + 1` cells and one more cell in the first
column. -/
def rowHook (j : ℕ) : YoungDiagram :=
  (colHook j).transpose

theorem mem_rowHook {j : ℕ} {x : ℕ × ℕ} :
    x ∈ rowHook j ↔ (x.1 = 0 ∧ x.2 < j + 1) ∨ x = (1, 0) := by
  rw [rowHook, mem_transpose, mem_colHook]
  obtain ⟨a, b⟩ := x
  simp [Prod.ext_iff, and_comm]

theorem card_rowHook (j : ℕ) : (rowHook j).card = j + 2 := by
  rw [rowHook, card_transpose, card_colHook]

theorem rowDiagram_le_succ (j : ℕ) : rowDiagram j ≤ rowDiagram (j + 1) :=
  YoungDiagram.transpose_mono (colDiagram_le_succ j)

theorem rowDiagram_le_rowHook (j : ℕ) : rowDiagram (j + 1) ≤ rowHook j :=
  YoungDiagram.transpose_mono (colDiagram_le_colHook j)

/-- A diagram with `j` cells inside the row with `j + 1` cells is the row with `j` cells. -/
theorem eq_rowDiagram_of_le {μ : YoungDiagram} {j : ℕ} (h : μ ≤ rowDiagram (j + 1))
    (hc : μ.card = j) : μ = rowDiagram j := by
  have h1 : μ.transpose = colDiagram j :=
    eq_colDiagram_of_le (by
      have := YoungDiagram.transpose_mono h
      rwa [rowDiagram, transpose_transpose] at this) (by rw [card_transpose, hc])
  rw [rowDiagram, ← h1, transpose_transpose]

/-- A diagram with `j + 2` cells containing the row with `j + 1` cells is the row with
`j + 2` cells or the diagram `(j + 1, 1)`. -/
theorem eq_of_rowDiagram_le {μ : YoungDiagram} {j : ℕ} (h : rowDiagram (j + 1) ≤ μ)
    (hc : μ.card = j + 2) : μ = rowDiagram (j + 2) ∨ μ = rowHook j := by
  have h1 : μ.transpose = colDiagram (j + 2) ∨ μ.transpose = colHook j :=
    eq_of_colDiagram_le (by
      have := YoungDiagram.transpose_mono h
      rwa [rowDiagram, transpose_transpose] at this) (by rw [card_transpose, hc])
  rcases h1 with h1 | h1
  · left
    rw [rowDiagram, ← h1, transpose_transpose]
  · right
    rw [rowHook, ← h1, transpose_transpose]

theorem rowDiagram_one : rowDiagram 1 = colDiagram 1 :=
  eq_colDiagram_one (card_rowDiagram 1)

theorem rowDiagram_two : rowDiagram 2 = colHook 0 := by
  refine (eq_of_le_of_card_le (fun x hx => ?_) (by rw [card_rowDiagram, card_colHook])).symm
  rw [mem_colHook] at hx
  rw [mem_rowDiagram]
  rcases hx with hx | rfl
  · exact ⟨by omega, by omega⟩
  · exact ⟨rfl, by norm_num⟩

namespace YDn

variable (n : ℕ)

theorem colLen_zero_le {μ : YoungDiagram} (h : (n, 0) ∉ μ) : μ.colLen 0 ≤ n := by
  rw [mem_iff_lt_colLen] at h
  omega

/-- The column with `j ≤ n` cells, as a diagram with at most `n` rows. -/
def colLabel {j : ℕ} (hj : j ≤ n) : YDn n j :=
  ⟨colDiagram j, card_colDiagram j, colLen_zero_le n (by rw [mem_colDiagram]; omega)⟩

/-- The row with `j` cells, as a diagram with at most `n` rows, `n ≥ 1`. -/
def rowLabel (hn : 1 ≤ n) (j : ℕ) : YDn n j :=
  ⟨rowDiagram j, card_rowDiagram j, colLen_zero_le n (by rw [mem_rowDiagram]; omega)⟩

/-- The diagram `(2, 1^j)`, `j + 1 ≤ n`, as a diagram with at most `n` rows. -/
def colHookLabel {j : ℕ} (hj : j + 1 ≤ n) : YDn n (j + 2) :=
  ⟨colHook j, card_colHook j, colLen_zero_le n (by
    rw [mem_colHook, Prod.ext_iff]
    simp only
    omega)⟩

/-- The diagram `(j + 1, 1)`, as a diagram with at most `n` rows, `n ≥ 2`. -/
def rowHookLabel (hn : 2 ≤ n) (j : ℕ) : YDn n (j + 2) :=
  ⟨rowHook j, card_rowHook j, colLen_zero_le n (by
    rw [mem_rowHook, Prod.ext_iff]
    simp only
    omega)⟩

/-- The labels of the column chain: the columns up to the level `n`, rows beyond. -/
def colChainC (hn : 2 ≤ n) (j : ℕ) : YDn n j :=
  if hj : j ≤ n then colLabel n hj else rowLabel n (by omega) j

/-- The other successors of the column chain: the diagrams `(2, 1^(j-1))` up to the level
`n`. -/
def colChainH (hn : 2 ≤ n) : ∀ j, YDn n (j + 1)
  | 0 => rowLabel n (by omega) 1
  | j + 1 => if hj : j + 1 ≤ n then colHookLabel n hj else rowHookLabel n hn j

/-- The other successors of the row chain: the diagrams `(j, 1)`. -/
def rowChainH (hn : 2 ≤ n) : ∀ j, YDn n (j + 1)
  | 0 => rowLabel n (by omega) 1
  | j + 1 => rowHookLabel n hn j

/-- **The column chain.** The columns `(1^j)` for `j ≤ n`, each the only predecessor of the
next, with the other successors `(2, 1^(j-1))` of the columns; the chain stops at the column
with `n` cells, whose only successor with at most `n` rows is `(2, 1^(n-1))`. -/
def colChain (hn : 2 ≤ n) : PieriSystem.LabelChain (YDn.edge n) (n : ℕ∞) where
  c := colChainC n hn
  h := colChainH n hn
  pred j hj i := by
    have hj' : j + 1 ≤ n := by exact_mod_cast hj
    rw [colChainC, dif_pos hj', colChainC, dif_pos (by omega)]
    constructor
    · intro h
      exact Subtype.ext (eq_colDiagram_of_le h i.2.1)
    · rintro rfl
      exact colDiagram_le_succ j
  succ_zero i := by
    rw [colChainC, dif_pos (Nat.zero_le n), colChainC, dif_pos (by omega)]
    constructor
    · intro _
      exact Subtype.ext (eq_colDiagram_one i.2.1)
    · rintro rfl x hx
      exact absurd (mem_colDiagram.1 hx).2 (Nat.not_lt_zero _)
  succ j hj1 hj i := by
    have hj' : j ≤ n := by exact_mod_cast hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [colChainC, dif_pos hj']
    change colDiagram (j + 1) ≤ i.1 ↔ _
    rw [colChainH, dif_pos hj']
    constructor
    · intro h
      rcases eq_of_colDiagram_le h i.2.1 with h1 | h1
      · have h2 : j + 2 ≤ n := by
          have h3 : (j + 1, 0) ∈ i.1 := by
            rw [h1, mem_colDiagram]
            exact ⟨rfl, by omega⟩
          rw [mem_iff_lt_colLen] at h3
          have := i.2.2
          omega
        refine Or.inl ⟨?_, by exact_mod_cast h2⟩
        rw [colChainC, dif_pos h2]
        exact Subtype.ext h1
      · exact Or.inr (Subtype.ext h1)
    · rintro (⟨rfl, h⟩ | rfl)
      · have h2 : j + 2 ≤ n := by exact_mod_cast h
        rw [colChainC, dif_pos h2]
        exact colDiagram_le_succ (j + 1)
      · exact colDiagram_le_colHook j
  h_ne j hj1 _ := by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    intro h
    have h' := congrArg Subtype.val h
    rw [colChainH, colChainC] at h'
    by_cases hj : j + 1 ≤ n
    · rw [dif_pos hj] at h'
      by_cases hj2 : j + 2 ≤ n
      · rw [dif_pos hj2] at h'
        have h1 : ((0, 1) : ℕ × ℕ) ∈ colDiagram (j + 2) := by
          rw [← show colHook j = colDiagram (j + 2) from h', mem_colHook]
          exact Or.inr rfl
        rw [mem_colDiagram] at h1
        exact absurd h1.1 (by norm_num)
      · rw [dif_neg hj2] at h'
        have h1 : ((1, 0) : ℕ × ℕ) ∈ rowDiagram (j + 2) := by
          rw [← show colHook j = rowDiagram (j + 2) from h', mem_colHook]
          exact Or.inl ⟨rfl, by simp only; omega⟩
        rw [mem_rowDiagram] at h1
        exact absurd h1.1 (by norm_num)
    · rw [dif_neg hj, dif_neg (by omega)] at h'
      have h1 : ((1, 0) : ℕ × ℕ) ∈ rowDiagram (j + 2) := by
        rw [← show rowHook j = rowDiagram (j + 2) from h', mem_rowHook]
        exact Or.inr rfl
      rw [mem_rowDiagram] at h1
      exact absurd h1.1 (by norm_num)

/-- **The row chain.** The rows `(j)`, each the only predecessor of the next, with the other
successors `(j, 1)` of the rows; the chain never stops. -/
def rowChain (hn : 2 ≤ n) : PieriSystem.LabelChain (YDn.edge n) ⊤ where
  c := rowLabel n (by omega)
  h := rowChainH n hn
  pred j _ i := by
    constructor
    · intro h
      exact Subtype.ext (eq_rowDiagram_of_le h i.2.1)
    · rintro rfl
      exact rowDiagram_le_succ j
  succ_zero i := by
    constructor
    · intro _
      exact Subtype.ext ((eq_colDiagram_one i.2.1).trans rowDiagram_one.symm)
    · rintro rfl x hx
      exact absurd (mem_rowDiagram.1 hx).2 (Nat.not_lt_zero _)
  succ j hj1 _ i := by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    change rowDiagram (j + 1) ≤ i.1 ↔ _
    rw [rowChainH]
    constructor
    · intro h
      rcases eq_of_rowDiagram_le h i.2.1 with h1 | h1
      · exact Or.inl ⟨Subtype.ext h1, le_top⟩
      · exact Or.inr (Subtype.ext h1)
    · rintro (⟨rfl, -⟩ | rfl)
      · exact rowDiagram_le_succ (j + 1)
      · exact rowDiagram_le_rowHook j
  h_ne j hj1 _ := by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    intro h
    have h' := congrArg Subtype.val h
    rw [rowChainH] at h'
    have h1 : ((1, 0) : ℕ × ℕ) ∈ rowDiagram (j + 2) := by
      rw [← show rowHook j = rowDiagram (j + 2) from h', mem_rowHook]
      exact Or.inr rfl
    rw [mem_rowDiagram] at h1
    exact absurd h1.1 (by norm_num)

variable {n}

/-- The labels of the column chain up to the level `n` are the columns. -/
theorem colChain_c_cells (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) (x : ℕ × ℕ) :
    x ∈ ((colChain n hn).c j).1 ↔ x.2 = 0 ∧ x.1 < j := by
  change x ∈ (colChainC n hn j).1 ↔ _
  rw [colChainC, dif_pos hj]
  exact mem_colDiagram

/-- The labels of the row chain are the rows. -/
theorem rowChain_c_cells (hn : 2 ≤ n) (j : ℕ) (x : ℕ × ℕ) :
    x ∈ ((rowChain n hn).c j).1 ↔ x.1 = 0 ∧ x.2 < j :=
  mem_rowDiagram

/-- The two chains have the same label at the level one: the diagram with one cell. -/
theorem rowChain_c_one (hn : 2 ≤ n) : (rowChain n hn).c 1 = (colChain n hn).c 1 := by
  change rowLabel n (by omega) 1 = colChainC n hn 1
  rw [colChainC, dif_pos (by omega)]
  exact Subtype.ext rowDiagram_one

/-- The row with two cells is the other successor of the first label of the column chain. -/
theorem rowChain_c_two (hn : 2 ≤ n) : (rowChain n hn).c 2 = (colChain n hn).h 1 := by
  change rowLabel n (by omega) 2 = colChainH n hn 1
  rw [colChainH, dif_pos (by omega)]
  exact Subtype.ext rowDiagram_two

/-- A diagram with a cell in the second row and a cell in the second column is not a label of
the column chain. -/
theorem colChain_c_ne (hn : 2 ≤ n) (j : ℕ) {μ : YoungDiagram} (h01 : (0, 1) ∈ μ)
    (h10 : (1, 0) ∈ μ) : ((colChain n hn).c j).1 ≠ μ := by
  change (colChainC n hn j).1 ≠ μ
  rintro rfl
  rw [colChainC] at h01 h10
  by_cases hj : j ≤ n
  · rw [dif_pos hj] at h01
    exact absurd (mem_colDiagram.1 h01).1 (by norm_num)
  · rw [dif_neg hj] at h10
    exact absurd (mem_rowDiagram.1 h10).1 (by norm_num)

/-- A diagram with a cell in the second row is not a label of the row chain. -/
theorem rowChain_c_ne (hn : 2 ≤ n) (j : ℕ) {μ : YoungDiagram} (h10 : (1, 0) ∈ μ) :
    ((rowChain n hn).c j).1 ≠ μ := by
  rintro rfl
  exact absurd (mem_rowDiagram.1 h10).1 (by norm_num)

/-- The diagram `(2, 1, 1)` is not a label of the column chain. -/
theorem colChain_c_ne_two_one_one (hn : 2 ≤ n) (j : ℕ) :
    ((colChain n hn).c j).1 ≠ ofRowLens [2, 1, 1] (by decide) :=
  colChain_c_ne hn j (mem_ofRowLens.2 ⟨by decide, by decide⟩)
    (mem_ofRowLens.2 ⟨by decide, by decide⟩)

/-- The diagram `(2, 1)` is not a label of the row chain. -/
theorem rowChain_c_ne_two_one (hn : 2 ≤ n) (j : ℕ) :
    ((rowChain n hn).c j).1 ≠ ofRowLens [2, 1] (by decide) :=
  rowChain_c_ne hn j (mem_ofRowLens.2 ⟨by decide, by decide⟩)

/-- The diagram `(3, 1)` is not a label of the row chain. -/
theorem rowChain_c_ne_three_one (hn : 2 ≤ n) (j : ℕ) :
    ((rowChain n hn).c j).1 ≠ ofRowLens [3, 1] (by decide) :=
  rowChain_c_ne hn j (mem_ofRowLens.2 ⟨by decide, by decide⟩)

end YDn

end KazhdanWenzl
