/-
The deficit of an alcove diagram: the number of cells missing from a rectangle.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels

/-!
# The deficit of an alcove diagram

An alcove diagram `μ` with `m` cells and first row of length `a` lies in the rectangle with `n`
rows of length `a`; its deficit `n * a - m` is the number of cells of the rectangle outside `μ`.

* `KazhdanWenzl.Alc.deficit_eq_zero_iff`: the deficit vanishes exactly for the rectangles.
* `KazhdanWenzl.Alc.exists_edge_deficit_lt`: an alcove diagram of positive deficit is
  contained in an alcove diagram with one more cell and a smaller deficit: a cell can be added
  to the first row that is shorter than the first row of the diagram.

So every alcove diagram is joined to a rectangle by a path of alcove diagrams.
-/

namespace KazhdanWenzl

namespace Alc

open YoungDiagram

variable {n l : ℕ}

/-- The deficit of an alcove diagram with `m` cells: `n` times the length of its first row,
minus `m`. -/
def deficit {m : ℕ} (μ : Alc n l m) : ℕ :=
  n * μ.1.1.rowLen 0 - m

/-- An alcove diagram lies in the rectangle with `n` rows of the length of its first row. -/
theorem cells_subset_rect {m : ℕ} (μ : Alc n l m) :
    μ.1.1.cells ⊆ Finset.range n ×ˢ Finset.range (μ.1.1.rowLen 0) := by
  intro x hx
  rw [mem_cells] at hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨μ.fst_lt hx, ?_⟩
  have h1 : x.2 < μ.1.1.rowLen x.1 := mem_iff_lt_rowLen.1 hx
  have h2 : μ.1.1.rowLen x.1 ≤ μ.1.1.rowLen 0 := μ.1.1.rowLen_anti 0 x.1 (Nat.zero_le _)
  omega

/-- The deficit of an alcove diagram vanishes exactly when the diagram is the rectangle with
`n` rows of the length of its first row. -/
theorem deficit_eq_zero_iff {m : ℕ} (μ : Alc n l m) :
    μ.deficit = 0 ↔ ∀ x : ℕ × ℕ, x ∈ μ.1.1 ↔ x.1 < n ∧ x.2 < μ.1.1.rowLen 0 := by
  have hcard : μ.1.1.cells.card = m := μ.1.2.1
  have hrect : (Finset.range n ×ˢ Finset.range (μ.1.1.rowLen 0)).card = n * μ.1.1.rowLen 0 := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  constructor
  · intro h x
    have hle : (Finset.range n ×ˢ Finset.range (μ.1.1.rowLen 0)).card ≤ μ.1.1.cells.card := by
      rw [hrect, hcard]
      exact Nat.sub_eq_zero_iff_le.1 h
    have heq := Finset.eq_of_subset_of_card_le μ.cells_subset_rect hle
    rw [← mem_cells, heq, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  · intro h
    have heq : μ.1.1.cells = Finset.range n ×ˢ Finset.range (μ.1.1.rowLen 0) := by
      ext x
      rw [mem_cells, h x, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h1 : m = n * μ.1.1.rowLen 0 := hcard.symm.trans (by rw [heq, hrect])
    exact Nat.sub_eq_zero_iff_le.2 h1.ge

/-- An alcove diagram of positive deficit is contained in an alcove diagram with one more cell
and a smaller deficit. -/
theorem exists_edge_deficit_lt {m : ℕ} (μ : Alc n l m) (h : μ.deficit ≠ 0) :
    ∃ ν : Alc n l (m + 1), edge n l m μ ν ∧ ν.deficit < μ.deficit := by
  have hcard : μ.1.1.cells.card = m := μ.1.2.1
  have hlt : m < n * μ.1.1.rowLen 0 := by
    unfold deficit at h
    omega
  -- a cell of the rectangle outside the diagram gives a row shorter than the first row
  obtain ⟨x, hx, hxμ⟩ : ∃ x ∈ Finset.range n ×ˢ Finset.range (μ.1.1.rowLen 0),
      x ∉ μ.1.1.cells := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    rw [Finset.card_product, Finset.card_range, Finset.card_range, hcard]
    exact hlt
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
  rw [mem_cells, mem_iff_lt_rowLen] at hxμ
  have hex : ∃ i, μ.1.1.rowLen i < μ.1.1.rowLen 0 := ⟨x.1, by omega⟩
  classical
  set i := Nat.find hex with hi
  have hi1 : μ.1.1.rowLen i < μ.1.1.rowLen 0 := Nat.find_spec hex
  have hin : i < n := by
    have h1 : i ≤ x.1 := Nat.find_min' hex (by omega)
    omega
  have hi0 : i ≠ 0 := fun h0 => by
    rw [h0] at hi1
    exact lt_irrefl _ hi1
  have hprev : μ.1.1.rowLen 0 ≤ μ.1.1.rowLen (i - 1) := by
    have h1 := Nat.find_min hex (m := i - 1) (by omega)
    omega
  -- the cell at the end of that row can be added
  set c : ℕ × ℕ := (i, μ.1.1.rowLen i) with hc
  have hcμ : c ∉ μ.1.1 := by
    rw [hc, mem_iff_lt_rowLen]
    exact lt_irrefl _
  have h₁ : c.1 = 0 ∨ (c.1 - 1, c.2) ∈ μ.1.1 := by
    right
    rw [hc, mem_iff_lt_rowLen]
    simp only
    omega
  have h₂ : c.2 = 0 ∨ (c.1, c.2 - 1) ∈ μ.1.1 := by
    by_cases h0 : μ.1.1.rowLen i = 0
    · exact Or.inl h0
    · right
      rw [hc, mem_iff_lt_rowLen]
      simp only
      omega
  have hmem : ∀ y : ℕ × ℕ, y ∈ μ.1.1.insertCell c h₁ h₂ ↔ y = c ∨ y ∈ μ.1.1 := fun y => by
    rw [← mem_cells, ← mem_cells]
    exact Finset.mem_insert
  have hle : μ.1.1 ≤ μ.1.1.insertCell c h₁ h₂ := fun y hy => (hmem y).2 (Or.inr hy)
  have hrow : (μ.1.1.insertCell c h₁ h₂).rowLen 0 = μ.1.1.rowLen 0 := by
    refine eq_of_forall_lt_iff fun j => ?_
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, hmem]
    constructor
    · rintro (h1 | h1)
      · exact absurd (congrArg Prod.fst h1).symm hi0
      · exact h1
    · exact Or.inr
  refine ⟨mk' (μ.1.1.insertCell c h₁ h₂) ?_ (fun h1 => ?_) (fun j hj => ?_), hle, ?_⟩
  · change (insert c μ.1.1.cells).card = m + 1
    rw [Finset.card_insert_of_notMem (fun h1 => hcμ ((mem_cells _).1 h1)), hcard]
  · rcases (hmem _).1 h1 with h2 | h2
    · have h3 : n = i := congrArg Prod.fst h2
      omega
    · exact absurd (μ.fst_lt h2) (lt_irrefl n)
  · rcases (hmem _).1 hj with h2 | h2
    · exact absurd (congrArg Prod.fst h2).symm hi0
    · exact hle (μ.mem_of_mem h2)
  · unfold deficit
    rw [mk'_val, hrow]
    omega

end Alc

end KazhdanWenzl
