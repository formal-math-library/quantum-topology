import Canon.Lemmas.KazhdanWenzl.PieriPower
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# Alcove labels

The labels of the simple objects of the Verlinde category of `SL_n` at a root of unity `q` with
`q ^ 2` of order `l > n`: the Young diagrams with at most `n` rows whose first row exceeds the
`n`-th row by at most `l - n`, graded by the number of cells, with inclusion as the relation
between consecutive levels.

* `KazhdanWenzl.Alc n l m`, `KazhdanWenzl.Alc.edge`: the labels and the relation.
* `KazhdanWenzl.Alc.colChain`, `KazhdanWenzl.Alc.rowChain`: for `l ≥ n + 2` the chain of the
  columns, which stops at the level `n`, and the chain of the rows, which stops at the level
  `l - n`.
* `KazhdanWenzl.Alc.subsingleton_of_level_one`: for `l = n + 1` there is at most one label at
  each level.
* `KazhdanWenzl.Alc.nonempty_pieriPath`: every label is reached by a path of labels.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory YoungDiagram

/-- The first row of a Young diagram exceeds the row of index `i` by at most `K` exactly when
the row of index `i` has a cell in the column of index `c` whenever the first row has one in the
column of index `c + K`. -/
theorem rowLen_zero_le_iff {μ : YoungDiagram} {i K : ℕ} :
    μ.rowLen 0 ≤ μ.rowLen i + K ↔ ∀ c, (0, c + K) ∈ μ → (i, c) ∈ μ := by
  constructor
  · intro h c hc
    rw [mem_iff_lt_rowLen] at hc ⊢
    omega
  · intro h
    by_contra hlt
    have h1 : (0, μ.rowLen i + K) ∈ μ := by
      rw [mem_iff_lt_rowLen]
      omega
    have h2 := h _ h1
    rw [mem_iff_lt_rowLen] at h2
    omega

/-- The diagram with `j` cells in `n` rows filled column by column: the cell in the row of index
`i < n` and the column of index `c` belongs to it when `c * n + i < j`. -/
def fillDiagram (n j : ℕ) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range j).filter fun x => x.2 * n + x.1 < j
  isLowerSet := fun a b hba ha => by
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_range] at ha ⊢
    have h1 := (Prod.le_def.1 hba).1
    have h2 := (Prod.le_def.1 hba).2
    have h3 : b.2 * n ≤ a.2 * n := Nat.mul_le_mul_right n h2
    omega

theorem mem_fillDiagram {n j : ℕ} {x : ℕ × ℕ} :
    x ∈ fillDiagram n j ↔ x.1 < n ∧ x.2 * n + x.1 < j := by
  rw [← mem_cells]
  simp only [fillDiagram, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    have h3 : x.2 * 1 ≤ x.2 * n := Nat.mul_le_mul_left x.2 (by omega)
    omega

theorem card_fillDiagram {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : (fillDiagram n j).card = j := by
  have h : (fillDiagram n j).cells.card = (Finset.range j).card := by
    refine Finset.card_nbij' (fun x => x.2 * n + x.1) (fun k => (k % n, k / n)) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := mem_fillDiagram.1 ((mem_cells _).1 hx)
      exact Finset.mem_coe.2 (Finset.mem_range.2 hx'.2)
    · intro k hk
      have hk' : k < j := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      refine Finset.mem_coe.2 ((mem_cells _).2 (mem_fillDiagram.2 ⟨Nat.mod_lt k (by omega), ?_⟩))
      change k / n * n + k % n < j
      rw [Nat.div_add_mod' k n]
      exact hk'
    · intro x hx
      have hx' := mem_fillDiagram.1 ((mem_cells _).1 hx)
      refine Prod.ext ?_ ?_
      · change (x.2 * n + x.1) % n = x.1
        rw [Nat.mul_add_mod_of_lt hx'.1]
      · change (x.2 * n + x.1) / n = x.2
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx'.1, add_zero]
    · intro k _
      exact Nat.div_add_mod' k n
  rw [YoungDiagram.card, h, Finset.card_range]

/-- The alcove diagrams of level `l - n` with `m` cells: the Young diagrams with `m` cells and
at most `n` rows whose first row exceeds the `n`-th row by at most `l - n`. -/
def Alc (n l m : ℕ) : Type :=
  {μ : YDn n m // μ.1.rowLen 0 ≤ μ.1.rowLen (n - 1) + (l - n)}

namespace Alc

variable (n l : ℕ)

/-- There are finitely many alcove diagrams with `m` cells. -/
noncomputable instance fintype (m : ℕ) : Fintype (Alc n l m) :=
  Fintype.ofFinite {μ : YDn n m // μ.1.rowLen 0 ≤ μ.1.rowLen (n - 1) + (l - n)}

/-- The relation between consecutive levels of alcove diagrams: inclusion. -/
def edge (m : ℕ) (μ : Alc n l m) (μ' : Alc n l (m + 1)) : Prop :=
  μ.1.1 ≤ μ'.1.1

variable {n l}

theorem ext {m : ℕ} {μ ν : Alc n l m} (h : μ.1.1 = ν.1.1) : μ = ν :=
  Subtype.ext (Subtype.ext h)

/-- An alcove diagram from a Young diagram: the data of its number of cells, the bound on its
rows and the alcove inequality in the form of `KazhdanWenzl.rowLen_zero_le_iff`. -/
def mk' {m : ℕ} (μ : YoungDiagram) (hc : μ.card = m) (hn : (n, 0) ∉ μ)
    (ha : ∀ c, (0, c + (l - n)) ∈ μ → (n - 1, c) ∈ μ) : Alc n l m :=
  ⟨⟨μ, hc, YDn.colLen_zero_le n hn⟩, rowLen_zero_le_iff.2 ha⟩

@[simp]
theorem mk'_val {m : ℕ} (μ : YoungDiagram) (hc : μ.card = m) (hn : (n, 0) ∉ μ)
    (ha : ∀ c, (0, c + (l - n)) ∈ μ → (n - 1, c) ∈ μ) : (mk' μ hc hn ha).1.1 = μ :=
  rfl

/-- The cells of an alcove diagram lie in the first `n` rows. -/
theorem fst_lt {m : ℕ} (μ : Alc n l m) {x : ℕ × ℕ} (hx : x ∈ μ.1.1) : x.1 < n := by
  have h1 : (x.1, 0) ∈ μ.1.1 := μ.1.1.up_left_mem le_rfl (Nat.zero_le _) hx
  rw [mem_iff_lt_colLen] at h1
  have := μ.1.2.2
  omega

/-- The alcove inequality: the last row has a cell in the column of index `c` whenever the
first row has one in the column of index `c + (l - n)`. -/
theorem mem_of_mem {m : ℕ} (μ : Alc n l m) {c : ℕ} (hc : (0, c + (l - n)) ∈ μ.1.1) :
    (n - 1, c) ∈ μ.1.1 :=
  rowLen_zero_le_iff.1 μ.2 c hc

variable (n l)

/-- The alcove diagram with `j` cells filled column by column, `1 ≤ n < l`. -/
def fill (hn : 1 ≤ n) (hl : n < l) (j : ℕ) : Alc n l j :=
  mk' (fillDiagram n j) (card_fillDiagram hn j)
    (fun h => absurd (mem_fillDiagram.1 h).1 (lt_irrefl n))
    (fun c hc => by
      rw [mem_fillDiagram] at hc ⊢
      simp only at hc ⊢
      have h1 : (c + 1) * n ≤ (c + (l - n)) * n := Nat.mul_le_mul_right n (by omega)
      have h2 : (c + 1) * n = c * n + n := Nat.succ_mul c n
      omega)

/-- The column with `j ≤ n` cells as an alcove diagram, `l > n`. -/
def colLabel (hl : n < l) {j : ℕ} (hj : j ≤ n) : Alc n l j :=
  mk' (colDiagram j) (card_colDiagram j) (by rw [mem_colDiagram]; omega)
    (fun c hc => by
      rw [mem_colDiagram] at hc
      omega)

/-- The diagram `(2, 1^j)`, `j + 1 ≤ n`, as an alcove diagram, `l ≥ n + 2`. -/
def colHookLabel (hl : n + 2 ≤ l) {j : ℕ} (hj : j + 1 ≤ n) : Alc n l (j + 2) :=
  mk' (colHook j) (card_colHook j)
    (by
      rw [mem_colHook, Prod.ext_iff]
      simp only
      omega)
    (fun c hc => by
      rw [mem_colHook, Prod.ext_iff] at hc
      simp only at hc
      omega)

/-- The row with `j ≤ l - n` cells as an alcove diagram, `n ≥ 1`. -/
def rowLabel (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ l - n) : Alc n l j :=
  mk' (rowDiagram j) (card_rowDiagram j) (by rw [mem_rowDiagram]; omega)
    (fun c hc => by
      rw [mem_rowDiagram] at hc
      omega)

/-- The diagram `(j + 1, 1)`, `j + 1 ≤ l - n`, as an alcove diagram, `n ≥ 2`. -/
def rowHookLabel (hn : 2 ≤ n) {j : ℕ} (hj : j + 1 ≤ l - n) : Alc n l (j + 2) :=
  mk' (rowHook j) (card_rowHook j)
    (by
      rw [mem_rowHook, Prod.ext_iff]
      simp only
      omega)
    (fun c hc => by
      rw [mem_rowHook, Prod.ext_iff] at hc
      simp only at hc
      omega)

/-- The labels of the column chain: the columns up to the level `n`. -/
def colChainC (hn : 2 ≤ n) (hl : n + 2 ≤ l) (j : ℕ) : Alc n l j :=
  if hj : j ≤ n then colLabel n l (by omega) hj else fill n l (by omega) (by omega) j

/-- The other successors of the column chain: the diagrams `(2, 1^(j-1))` up to the level
`n`. -/
def colChainH (hn : 2 ≤ n) (hl : n + 2 ≤ l) : ∀ j, Alc n l (j + 1)
  | 0 => fill n l (by omega) (by omega) 1
  | j + 1 => if hj : j + 1 ≤ n then colHookLabel n l hl hj
      else fill n l (by omega) (by omega) (j + 2)

/-- The labels of the row chain: the rows up to the level `l - n`. -/
def rowChainC (hn : 2 ≤ n) (hl : n + 2 ≤ l) (j : ℕ) : Alc n l j :=
  if hj : j ≤ l - n then rowLabel n l (by omega) hj else fill n l (by omega) (by omega) j

/-- The other successors of the row chain: the diagrams `(j, 1)` up to the level `l - n`. -/
def rowChainH (hn : 2 ≤ n) (hl : n + 2 ≤ l) : ∀ j, Alc n l (j + 1)
  | 0 => fill n l (by omega) (by omega) 1
  | j + 1 => if hj : j + 1 ≤ l - n then rowHookLabel n l hn hj
      else fill n l (by omega) (by omega) (j + 2)

/-- The column chain of the alcove diagrams at level `l - n ≥ 2`: the columns `(1^j)` for
`j ≤ n`, with the other successors `(2, 1^(j-1))`; it stops at the level `n`. -/
def colChain (hn : 2 ≤ n) (hl : n + 2 ≤ l) : PieriSystem.LabelChain (edge n l) (n : ℕ∞) where
  c := colChainC n l hn hl
  h := colChainH n l hn hl
  pred j hj i := by
    have hj' : j + 1 ≤ n := by exact_mod_cast hj
    rw [colChainC, dif_pos hj', colChainC, dif_pos (by omega)]
    constructor
    · intro h
      exact ext (eq_colDiagram_of_le h i.1.2.1)
    · rintro rfl
      exact colDiagram_le_succ j
  succ_zero i := by
    rw [colChainC, dif_pos (Nat.zero_le n), colChainC, dif_pos (by omega)]
    constructor
    · intro _
      exact ext (eq_colDiagram_one i.1.2.1)
    · rintro rfl x hx
      exact absurd (mem_colDiagram.1 hx).2 (Nat.not_lt_zero _)
  succ j hj1 hj i := by
    have hj' : j ≤ n := by exact_mod_cast hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [colChainC, dif_pos hj']
    change colDiagram (j + 1) ≤ i.1.1 ↔ _
    rw [colChainH, dif_pos hj']
    constructor
    · intro h
      rcases eq_of_colDiagram_le h i.1.2.1 with h1 | h1
      · have h2 : j + 2 ≤ n := by
          have h3 : (j + 1, 0) ∈ i.1.1 := by
            rw [h1, mem_colDiagram]
            exact ⟨rfl, by omega⟩
          have := i.fst_lt h3
          simp only at this
          omega
        refine Or.inl ⟨?_, by exact_mod_cast h2⟩
        rw [colChainC, dif_pos h2]
        exact ext h1
      · exact Or.inr (ext h1)
    · rintro (⟨rfl, h⟩ | rfl)
      · have h2 : j + 2 ≤ n := by exact_mod_cast h
        rw [colChainC, dif_pos h2]
        exact colDiagram_le_succ (j + 1)
      · exact colDiagram_le_colHook j
  h_ne j hj1 hj h := by
    have hj' : j + 1 ≤ n := by exact_mod_cast hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h' := congrArg (fun μ : Alc n l (j + 1 + 1) => μ.1.1) h
    rw [colChainH, colChainC, dif_pos (by omega), dif_pos hj'] at h'
    have h1 : ((0, 1) : ℕ × ℕ) ∈ colDiagram (j + 2) := by
      rw [← show colHook j = colDiagram (j + 2) from h', mem_colHook]
      exact Or.inr rfl
    rw [mem_colDiagram] at h1
    exact absurd h1.1 (by norm_num)

/-- The row chain of the alcove diagrams at level `l - n ≥ 2`: the rows `(j)` for `j ≤ l - n`,
with the other successors `(j, 1)`; it stops at the level `l - n`. -/
def rowChain (hn : 2 ≤ n) (hl : n + 2 ≤ l) :
    PieriSystem.LabelChain (edge n l) ((l - n : ℕ) : ℕ∞) where
  c := rowChainC n l hn hl
  h := rowChainH n l hn hl
  pred j hj i := by
    have hj' : j + 1 ≤ l - n := by exact_mod_cast hj
    rw [rowChainC, dif_pos hj', rowChainC, dif_pos (by omega)]
    constructor
    · intro h
      exact ext (eq_rowDiagram_of_le h i.1.2.1)
    · rintro rfl
      exact rowDiagram_le_succ j
  succ_zero i := by
    rw [rowChainC, dif_pos (Nat.zero_le _), rowChainC, dif_pos (by omega)]
    constructor
    · intro _
      exact ext ((eq_colDiagram_one i.1.2.1).trans rowDiagram_one.symm)
    · rintro rfl x hx
      exact absurd (mem_rowDiagram.1 hx).2 (Nat.not_lt_zero _)
  succ j hj1 hj i := by
    have hj' : j ≤ l - n := by exact_mod_cast hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [rowChainC, dif_pos hj']
    change rowDiagram (j + 1) ≤ i.1.1 ↔ _
    rw [rowChainH, dif_pos hj']
    constructor
    · intro h
      rcases eq_of_rowDiagram_le h i.1.2.1 with h1 | h1
      · have h2 : j + 2 ≤ l - n := by
          by_contra hlt
          have h3 : (0, (j + 1 - (l - n)) + (l - n)) ∈ i.1.1 := by
            rw [h1, mem_rowDiagram]
            exact ⟨rfl, by omega⟩
          have h4 := i.mem_of_mem h3
          rw [h1, mem_rowDiagram] at h4
          omega
        refine Or.inl ⟨?_, by exact_mod_cast h2⟩
        rw [rowChainC, dif_pos h2]
        exact ext h1
      · exact Or.inr (ext h1)
    · rintro (⟨rfl, h⟩ | rfl)
      · have h2 : j + 2 ≤ l - n := by exact_mod_cast h
        rw [rowChainC, dif_pos h2]
        exact rowDiagram_le_succ (j + 1)
      · exact rowDiagram_le_rowHook j
  h_ne j hj1 hj h := by
    have hj' : j + 1 ≤ l - n := by exact_mod_cast hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have h' := congrArg (fun μ : Alc n l (j + 1 + 1) => μ.1.1) h
    rw [rowChainH, rowChainC, dif_pos (by omega), dif_pos hj'] at h'
    have h1 : ((1, 0) : ℕ × ℕ) ∈ rowDiagram (j + 2) := by
      rw [← show rowHook j = rowDiagram (j + 2) from h', mem_rowHook]
      exact Or.inr rfl
    rw [mem_rowDiagram] at h1
    exact absurd h1.1 (by norm_num)

theorem colChain_c (hn : 2 ≤ n) (hl : n + 2 ≤ l) {j : ℕ} (hj : j ≤ n) :
    (colChain n l hn hl).c j = colLabel n l (by omega) hj := by
  change colChainC n l hn hl j = _
  rw [colChainC, dif_pos hj]

theorem colLabel_cells (hl : n < l) {j : ℕ} (hj : j ≤ n) (x : ℕ × ℕ) :
    x ∈ (colLabel n l hl hj).1.1 ↔ x.2 = 0 ∧ x.1 < j :=
  mem_colDiagram

/-- The two chains have the same label at the level one: the diagram with one cell. -/
theorem rowChain_c_one (hn : 2 ≤ n) (hl : n + 2 ≤ l) :
    (rowChain n l hn hl).c 1 = (colChain n l hn hl).c 1 := by
  change rowChainC n l hn hl 1 = colChainC n l hn hl 1
  rw [rowChainC, dif_pos (by omega), colChainC, dif_pos (by omega)]
  exact ext rowDiagram_one

/-- The row with two cells is the other successor of the column with one cell. -/
theorem rowChain_c_two (hn : 2 ≤ n) (hl : n + 2 ≤ l) :
    (rowChain n l hn hl).c 2 = (colChain n l hn hl).h 1 := by
  change rowChainC n l hn hl 2 = colChainH n l hn hl 1
  rw [rowChainC, dif_pos (by omega), colChainH, dif_pos (by omega)]
  exact ext rowDiagram_two

/-- In an alcove diagram of level `1` the cells are filled column by column: with a cell it
contains every cell of the first `n` rows in an earlier column. -/
theorem mem_of_snd_lt {m : ℕ} (μ : Alc n (n + 1) m) {x y : ℕ × ℕ} (hx : x ∈ μ.1.1)
    (hy : y.1 < n) (hxy : y.2 < x.2) : y ∈ μ.1.1 := by
  have h1 : (0, (x.2 - 1) + (n + 1 - n)) ∈ μ.1.1 :=
    μ.1.1.up_left_mem (Nat.zero_le _) (by omega) hx
  exact μ.1.1.up_left_mem (by omega) (by omega) (μ.mem_of_mem h1)

/-- At level `1` there is one alcove diagram with `m` cells. -/
theorem subsingleton_of_level_one (m : ℕ) : Subsingleton (Alc n (n + 1) m) := by
  refine ⟨fun μ ν => ?_⟩
  by_contra hne
  have key : ∀ μ ν : Alc n (n + 1) m, μ ≠ ν → ∃ x ∈ μ.1.1, x ∉ ν.1.1 := by
    intro μ ν h
    by_contra hcon
    exact h (ext (eq_of_le_of_card_le (fun x hx => by_contra fun hx' => hcon ⟨x, hx, hx'⟩)
      (by rw [μ.1.2.1, ν.1.2.1])))
  obtain ⟨x, hx, hx'⟩ := key μ ν hne
  obtain ⟨y, hy, hy'⟩ := key ν μ (Ne.symm hne)
  rcases lt_trichotomy x.2 y.2 with h | h | h
  · exact hx' (ν.mem_of_snd_lt n hy (μ.fst_lt hx) h)
  · rcases le_total x.1 y.1 with h1 | h1
    · exact hx' (ν.1.1.up_left_mem h1 h.le hy)
    · exact hy' (μ.1.1.up_left_mem h1 h.ge hx)
  · exact hy' (μ.mem_of_snd_lt n hx (ν.fst_lt hy) h)

/-- An alcove diagram with `m + 1` cells contains one with `m` cells: the cell at the end of
the last of the rows of maximal length can be removed. -/
theorem exists_edge (hl : n < l) (m : ℕ) (μ : Alc n l (m + 1)) :
    ∃ μ' : Alc n l m, edge n l m μ' μ := by
  set ν := μ.1.1 with hν
  have hcard : ν.cells.card = m + 1 := μ.1.2.1
  have hpos : 0 < ν.rowLen 0 := by
    obtain ⟨x, hx⟩ : ν.cells.Nonempty := Finset.card_pos.1 (by omega)
    have h0 : (0, 0) ∈ ν := ν.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells _).1 hx)
    rw [mem_iff_lt_rowLen] at h0
    exact h0
  have hcol : 0 < ν.colLen (ν.rowLen 0 - 1) := by
    have h0 : (0, ν.rowLen 0 - 1) ∈ ν := by
      rw [mem_iff_lt_rowLen]
      omega
    rw [mem_iff_lt_colLen] at h0
    exact h0
  set c : ℕ × ℕ := (ν.colLen (ν.rowLen 0 - 1) - 1, ν.rowLen 0 - 1) with hc
  have hmem : c ∈ ν := by
    rw [hc, mem_iff_lt_colLen]
    omega
  have h₁ : (c.1 + 1, c.2) ∉ ν := by
    rw [hc, mem_iff_lt_colLen]
    simp only
    omega
  have h₂ : (c.1, c.2 + 1) ∉ ν := fun h => by
    have h0 : (0, c.2 + 1) ∈ ν := ν.up_left_mem (Nat.zero_le _) le_rfl h
    rw [mem_iff_lt_rowLen, hc] at h0
    simp only at h0
    omega
  have hle : ν.eraseCell c h₁ h₂ ≤ ν :=
    YoungDiagram.cells_subset_iff.mp (Finset.erase_subset _ _)
  refine ⟨mk' (ν.eraseCell c h₁ h₂) ?_ (fun h => ?_) (fun c' hc' => ?_), hle⟩
  · have h := Finset.card_erase_add_one ((mem_cells _).2 hmem)
    change (ν.cells.erase c).card = m
    omega
  · exact absurd (μ.fst_lt (hle h)) (lt_irrefl n)
  · have h1 : (n - 1, c') ∈ ν := μ.mem_of_mem (hle hc')
    have h2 : (0, c' + (l - n)) ∈ ν := hle hc'
    rw [mem_iff_lt_rowLen] at h2
    rw [← mem_cells] at h1 ⊢
    change (n - 1, c') ∈ ν.cells.erase c
    refine Finset.mem_erase.2 ⟨fun h => ?_, h1⟩
    have h3 : c' = ν.rowLen 0 - 1 := congrArg Prod.snd h
    omega

/-- Every alcove diagram is reached by a path of alcove diagrams. -/
theorem nonempty_pieriPath (hn : 2 ≤ n) (hl : n < l) :
    ∀ (m : ℕ) (μ : Alc n l m), Nonempty (PieriPath (edge n l) m μ)
  | 0, _ => ⟨()⟩
  | m + 1, μ => by
    obtain ⟨μ', h⟩ := exists_edge n l hl m μ
    obtain ⟨p⟩ := nonempty_pieriPath hn hl m μ'
    exact ⟨⟨⟨μ', h⟩, p⟩⟩

end Alc

end KazhdanWenzl
