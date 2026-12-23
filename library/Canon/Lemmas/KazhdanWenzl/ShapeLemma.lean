/-
A Young diagram is determined by the diagrams with one box less, with three exceptions.
-/
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Young.Covers

/-!
# The shape lemma for Young diagrams

Let `lam` be a Young diagram with at least three boxes and let `ν j` be a family of diagrams
with as many boxes as `lam`.  Suppose that the diagrams obtained from the `ν j` by removing one
box are exactly the diagrams obtained from `lam` by removing one box, each of them arising from
exactly one `ν j`.  Then the family consists of `lam` alone, unless `lam` is one of the hooks
`(2, 1)`, `(3, 1)`, `(2, 1, 1)` and the family is `(3), (1, 1, 1)`, respectively `(4), (2, 2)`,
respectively `(1, 1, 1, 1), (2, 2)`.

In the representation theory of the symmetric groups and of the Hecke algebras this says that a
module whose restriction to the subalgebra on one strand less is that of the simple module of
shape `lam` is that simple module, except for these three shapes.

* `YoungDiagram.IsRemovable`: a cell of a diagram that can be removed.
* `YoungDiagram.exists_isRemovable_ge`: every cell lies weakly above and to the left of a corner.
* `YoungDiagram.exists_isRemovable_of_le_of_card`, `YoungDiagram.IsRemovable.exists_erase`: the
  diagrams with one box less are obtained by removing a corner.
* `YoungDiagram.shape_lemma`: the statement above.
-/

namespace YoungDiagram

/-- A removable cell, or corner, of a Young diagram: a cell of the diagram such that neither the
cell below it nor the cell to its right belongs to the diagram. -/
def IsRemovable (ν : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∈ ν ∧ (c.1 + 1, c.2) ∉ ν ∧ (c.1, c.2 + 1) ∉ ν

/-- Every cell of a Young diagram lies weakly above and weakly to the left of a corner. -/
theorem exists_isRemovable_ge {ν : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ν) :
    ∃ d, ν.IsRemovable d ∧ c.1 ≤ d.1 ∧ c.2 ≤ d.2 := by
  classical
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image
    (ν.cells.filter fun d => c.1 ≤ d.1 ∧ c.2 ≤ d.2) (fun d => d.1 + d.2)
    ⟨c, Finset.mem_filter.mpr ⟨(mem_cells c).mpr hc, le_rfl, le_rfl⟩⟩
  rw [Finset.mem_filter, mem_cells] at hd
  refine ⟨d, ⟨hd.1, fun h => ?_, fun h => ?_⟩, hd.2⟩
  · have := hmax (d.1 + 1, d.2)
      (Finset.mem_filter.mpr ⟨(mem_cells _).mpr h, by simp only; omega, hd.2.2⟩)
    simp only at this
    omega
  · have := hmax (d.1, d.2 + 1)
      (Finset.mem_filter.mpr ⟨(mem_cells _).mpr h, hd.2.1, by simp only; omega⟩)
    simp only at this
    omega

/-- A diagram contained in `ν` with one box less is `ν` without one of its corners. -/
theorem exists_isRemovable_of_le_of_card {μ ν : YoungDiagram} (h : μ ≤ ν)
    (hc : ν.card = μ.card + 1) : ∃ c, ν.IsRemovable c ∧ ∀ d, d ∈ μ ↔ d ∈ ν ∧ d ≠ c := by
  obtain ⟨c, hcμ, hins, -, -⟩ := exists_cell_of_le_of_card h hc
  have hmem : ∀ d, d ∈ ν ↔ d = c ∨ d ∈ μ := fun d => by
    rw [← mem_cells, hins, Finset.mem_insert, mem_cells]
  refine ⟨c, ⟨(hmem c).2 (Or.inl rfl), fun h1 => ?_, fun h2 => ?_⟩, fun d => ?_⟩
  · rcases (hmem _).1 h1 with e | h'
    · have := congrArg Prod.fst e
      simp only at this
      omega
    · exact hcμ (μ.up_left_mem (Nat.le_succ _) le_rfl h')
  · rcases (hmem _).1 h2 with e | h'
    · have := congrArg Prod.snd e
      simp only at this
      omega
    · exact hcμ (μ.up_left_mem le_rfl (Nat.le_succ _) h')
  · constructor
    · intro hd
      exact ⟨(hmem d).2 (Or.inr hd), fun e => hcμ (e ▸ hd)⟩
    · rintro ⟨hd, hne⟩
      exact ((hmem d).1 hd).resolve_left hne

/-- Removing a corner from a Young diagram gives a Young diagram with one box less. -/
theorem IsRemovable.exists_erase {ν : YoungDiagram} {c : ℕ × ℕ} (hc : ν.IsRemovable c) :
    ∃ μ : YoungDiagram, μ ≤ ν ∧ ν.card = μ.card + 1 ∧ ∀ d, d ∈ μ ↔ d ∈ ν ∧ d ≠ c := by
  classical
  have hlow : IsLowerSet (↑(ν.cells.erase c) : Set (ℕ × ℕ)) := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_erase, mem_cells] at ha ⊢
    obtain ⟨hac, haν⟩ := ha
    have hb : b ∈ ν := ν.up_left_mem (Prod.mk_le_mk.mp hba).1 (Prod.mk_le_mk.mp hba).2 haν
    refine ⟨fun hbc => ?_, hb⟩
    subst hbc
    have h1 := (Prod.mk_le_mk.mp hba).1
    have h2 := (Prod.mk_le_mk.mp hba).2
    rcases Nat.lt_or_ge b.1 a.1 with h3 | h3
    · exact hc.2.1 (ν.up_left_mem (i2 := a.1) (j2 := a.2) h3 h2 haν)
    · rcases Nat.lt_or_ge b.2 a.2 with h4 | h4
      · exact hc.2.2 (ν.up_left_mem (i2 := a.1) (j2 := a.2) h1 h4 haν)
      · exact hac (Prod.ext (le_antisymm h3 h1) (le_antisymm h4 h2))
  refine ⟨⟨ν.cells.erase c, hlow⟩, ?_, ?_, fun d => ?_⟩
  · exact cells_subset_iff.mp (Finset.erase_subset c ν.cells)
  · change ν.cells.card = (ν.cells.erase c).card + 1
    rw [Finset.card_erase_of_mem ((mem_cells c).mpr hc.1)]
    have := Finset.card_pos.mpr ⟨c, (mem_cells c).mpr hc.1⟩
    omega
  · change d ∈ ν.cells.erase c ↔ _
    rw [Finset.mem_erase, mem_cells, and_comm]

/-- The arithmetic core of the shape lemma.  Let `L` be the hook with `ℓ ≥ 2` cells in its
first row and `h ≥ 1` cells in its first column, and `N` the rectangle with corner `(p, q)`.
If `N` without its corner is `L` without the last cell of its first row, and the two removed
cells differ, then either `L` is the hook `(3, 1)` and `N` the square `(2, 2)`, or `L` has two
cells in its first row and `N` is a column with one cell more than the first column of `L`. -/
theorem hook_rectangle_aux (L N : ℕ → ℕ → Prop) (ℓ h p q : ℕ) (hℓ : 2 ≤ ℓ) (hh : 1 ≤ h)
    (hL : ∀ x y, L x y ↔ (x = 0 ∧ y < ℓ) ∨ (y = 0 ∧ x < h))
    (hN : ∀ x y, N x y ↔ x ≤ p ∧ y ≤ q)
    (hE : ∀ x y, (N x y ∧ ¬ (x = p ∧ y = q)) ↔ (L x y ∧ ¬ (x = 0 ∧ y = ℓ - 1)))
    (hne : ¬ (p = 0 ∧ q = ℓ - 1)) :
    (ℓ = 3 ∧ h = 2 ∧ p = 1 ∧ q = 1) ∨ (ℓ = 2 ∧ p = h ∧ q = 0) := by
  have e1 := hE 0 (ℓ - 1)
  have e2 := hE 0 (ℓ - 2)
  have e3 := hE p q
  have e4 := hE 1 1
  have e5 := hE 1 0
  have e6 := hE 2 0
  have e7 := hE h 0
  rw [hL, hN] at e1 e2 e3 e4 e5 e6 e7
  clear hE hL hN
  have hq : q + 2 = ℓ := by
    clear e3 e4 e5 e6 e7
    omega
  have hp : 1 ≤ p ∧ (q = 0 → h ≤ p) := by
    clear e1 e2 e4 e5 e6 e7
    omega
  clear e1 e2 e3
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · right
    clear e4 e5 e6
    omega
  · left
    have h4 : p = 1 ∧ q = 1 := by
      clear e5 e6 e7
      omega
    clear e4 e7
    omega

/-- A diagram whose cells are those of the diagram with row lengths `w` is that diagram. -/
theorem eq_ofRowLens_of_forall_mem {μ : YoungDiagram} {w : List ℕ} (hw : w.SortedGE)
    (h : ∀ x y, (x, y) ∈ μ ↔ ∃ hx : x < w.length, y < w[x]) : μ = ofRowLens w hw :=
  SetLike.ext fun c => (h c.1 c.2).trans mem_ofRowLens.symm

/-- **Shape lemma.**  Let `lam` be a Young diagram with at least three boxes and `ν j` a
family of diagrams with as many boxes as `lam`, such that every diagram obtained from some
`ν j` by removing a box is obtained from `lam` by removing a box, and every diagram obtained
from `lam` by removing a box is obtained in this way from exactly one `ν j`.  Then the family
has the single member `lam`, or it has two members, with different diagrams, in one of three cases:
`lam = (2, 1)` with `(3)` and `(1, 1, 1)`; `lam = (3, 1)` with `(4)` and `(2, 2)`;
`lam = (2, 1, 1)` with `(2, 2)` and `(1, 1, 1, 1)`.  In the exceptions `lam` has at most four
boxes.

For two boxes the statement fails: `(2)` and `(1, 1)` have the same diagram with one box
less. -/
theorem shape_lemma {ι : Type*} (lam : YoungDiagram) (ν : ι → YoungDiagram)
    (hm : 3 ≤ lam.card) (hcard : ∀ j, (ν j).card = lam.card)
    (ha : ∀ j μ, μ ≤ ν j → (ν j).card = μ.card + 1 → μ ≤ lam)
    (hb : ∀ μ, μ ≤ lam → lam.card = μ.card + 1 → ∃! j, μ ≤ ν j) :
    (∃ j, ν j = lam ∧ ∀ j', j' = j) ∨
      (lam.card ≤ 4 ∧ ∃ j₁ j₂, ν j₁ ≠ ν j₂ ∧ (∀ j, j = j₁ ∨ j = j₂) ∧
        ((lam = ofRowLens [2, 1] (by decide) ∧ ν j₁ = ofRowLens [3] (by decide) ∧
            ν j₂ = ofRowLens [1, 1, 1] (by decide)) ∨
          (lam = ofRowLens [3, 1] (by decide) ∧ ν j₁ = ofRowLens [4] (by decide) ∧
            ν j₂ = ofRowLens [2, 2] (by decide)) ∨
          (lam = ofRowLens [2, 1, 1] (by decide) ∧ ν j₁ = ofRowLens [2, 2] (by decide) ∧
            ν j₂ = ofRowLens [1, 1, 1, 1] (by decide)))) := by
  -- the hypotheses in terms of corners
  have hA : ∀ j c, (ν j).IsRemovable c →
      ∃ c', lam.IsRemovable c' ∧ ∀ d, (d ∈ ν j ∧ d ≠ c) ↔ (d ∈ lam ∧ d ≠ c') := by
    intro j c hc
    obtain ⟨μ, hle, hcd, hμ⟩ := hc.exists_erase
    obtain ⟨c', hc', hμ'⟩ :=
      exists_isRemovable_of_le_of_card (ha j μ hle hcd) (by rw [← hcard j]; exact hcd)
    exact ⟨c', hc', fun d => (hμ d).symm.trans (hμ' d)⟩
  have hB : ∀ c', lam.IsRemovable c' → ∃ j c, (ν j).IsRemovable c ∧
      (∀ d, (d ∈ ν j ∧ d ≠ c) ↔ (d ∈ lam ∧ d ≠ c')) ∧
      ∀ j', (∀ d, d ∈ lam ∧ d ≠ c' → d ∈ ν j') → j' = j := by
    intro c' hc'
    obtain ⟨μ, hle, hcd, hμ⟩ := hc'.exists_erase
    obtain ⟨j, hj, huniq⟩ := hb μ hle hcd
    obtain ⟨c, hc, hμ'⟩ := exists_isRemovable_of_le_of_card hj (by rw [hcard j]; exact hcd)
    exact ⟨j, c, hc, fun d => (hμ' d).symm.trans (hμ d), fun j' hj' =>
      huniq j' (SetLike.le_def.mpr fun d hd => hj' d ((hμ d).1 hd))⟩
  have hcorner : ∀ j, ∃ c, (ν j).IsRemovable c := by
    intro j
    have hpos : 0 < (ν j).cells.card := by
      have := hcard j
      change (ν j).cells.card = _ at this
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    obtain ⟨c, hc, -⟩ := exists_isRemovable_ge ((mem_cells d).mp hd)
    exact ⟨c, hc⟩
  by_cases hex : ∃ j, ν j = lam
  · -- a member equal to `lam` is the only member
    obtain ⟨j, hj⟩ := hex
    refine Or.inl ⟨j, hj, fun j' => ?_⟩
    obtain ⟨c, hc⟩ := hcorner j'
    obtain ⟨c', hc', hE⟩ := hA j' c hc
    obtain ⟨j₀, c₀, -, -, huniq⟩ := hB c' hc'
    have h1 : j' = j₀ := huniq j' fun d hd => ((hE d).2 hd).1
    have h2 : j = j₀ := huniq j fun d hd => hj ▸ hd.1
    exact h1.trans h2.symm
  · right
    push Not at hex
    -- the removed cells differ, and each lies outside the other diagram
    have hS : ∀ j c c', (ν j).IsRemovable c → lam.IsRemovable c' →
        (∀ d, (d ∈ ν j ∧ d ≠ c) ↔ (d ∈ lam ∧ d ≠ c')) → c ≠ c' ∧ c ∉ lam ∧ c' ∉ ν j := by
      intro j c c' hc hc' hE
      have hne : c ≠ c' := by
        rintro rfl
        refine hex j (SetLike.ext fun d => ?_)
        by_cases hd : d = c
        · subst hd
          exact ⟨fun _ => hc'.1, fun _ => hc.1⟩
        · have := hE d
          tauto
      exact ⟨hne, fun h => ((hE c).2 ⟨h, hne⟩).2 rfl, fun h => ((hE c').1 ⟨h, hne.symm⟩).2 rfl⟩
    -- each member has a single corner
    have hU : ∀ j c₁ c₂, (ν j).IsRemovable c₁ → (ν j).IsRemovable c₂ → c₁ = c₂ := by
      intro j c₁ c₂ h₁ h₂
      by_contra hne
      obtain ⟨c₁', hc₁', hE₁⟩ := hA j c₁ h₁
      obtain ⟨c₂', hc₂', hE₂⟩ := hA j c₂ h₂
      exact (hS j c₁ c₁' h₁ hc₁' hE₁).2.1 ((hE₂ c₁).1 ⟨h₁.1, hne⟩).1
    -- so each member is a rectangle
    have hR : ∀ j c, (ν j).IsRemovable c → ∀ x y, (x, y) ∈ ν j ↔ x ≤ c.1 ∧ y ≤ c.2 := by
      intro j c hc x y
      constructor
      · intro hd
        obtain ⟨c₀, hc₀, h1, h2⟩ := exists_isRemovable_ge hd
        rw [hU j c c₀ hc hc₀]
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact (ν j).up_left_mem h1 h2 hc.1
    -- the corners of `lam` lie in the first row or in the first column
    have hedge : ∀ c', lam.IsRemovable c' → c'.1 = 0 ∨ c'.2 = 0 := by
      intro c' hc'
      obtain ⟨j, c, hc, hE, -⟩ := hB c' hc'
      obtain ⟨hne, hcl, hc'ν⟩ := hS j c c' hc hc' hE
      by_contra hcon
      push Not at hcon
      obtain ⟨x, y⟩ := c'
      simp only at hcon
      have h1 : (x - 1, y) ∈ lam := lam.up_left_mem (Nat.sub_le _ _) le_rfl hc'.1
      have h2 : (x, y - 1) ∈ lam := lam.up_left_mem le_rfl (Nat.sub_le _ _) hc'.1
      have h1' := ((hE (x - 1, y)).2 ⟨h1, fun e => by
        have := congrArg Prod.fst e
        simp only at this
        omega⟩).1
      have h2' := ((hE (x, y - 1)).2 ⟨h2, fun e => by
        have := congrArg Prod.snd e
        simp only at this
        omega⟩).1
      rw [hR j c hc] at h1' h2'
      exact hc'ν ((hR j c hc x y).2 ⟨by omega, by omega⟩)
    -- so `lam` is a hook
    have hhook : ∀ x y, (x, y) ∈ lam → x = 0 ∨ y = 0 := by
      intro x y hd
      obtain ⟨c, hc, h1, h2⟩ := exists_isRemovable_ge hd
      simp only at h1 h2
      rcases hedge c hc with h | h
      · left
        omega
      · right
        omega
    obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = lam.rowLen 0 := ⟨_, rfl⟩
    obtain ⟨h, hhdef⟩ : ∃ h, h = lam.colLen 0 := ⟨_, rfl⟩
    have hL : ∀ x y, (x, y) ∈ lam ↔ (x = 0 ∧ y < ℓ) ∨ (y = 0 ∧ x < h) := by
      intro x y
      constructor
      · intro hd
        rcases hhook x y hd with rfl | rfl
        · exact Or.inl ⟨rfl, hℓdef ▸ mem_iff_lt_rowLen.mp hd⟩
        · exact Or.inr ⟨rfl, hhdef ▸ mem_iff_lt_colLen.mp hd⟩
      · rintro (⟨rfl, hy⟩ | ⟨rfl, hx⟩)
        · exact mem_iff_lt_rowLen.mpr (hℓdef ▸ hy)
        · exact mem_iff_lt_colLen.mpr (hhdef ▸ hx)
    have h00 : (0, 0) ∈ lam := by
      have hpos : 0 < lam.cells.card := by
        change 3 ≤ lam.cells.card at hm
        omega
      obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
      exact lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) ((mem_cells d).mp hd)
    have hℓ1 : 1 ≤ ℓ := hℓdef ▸ mem_iff_lt_rowLen.mp h00
    have hh1 : 1 ≤ h := hhdef ▸ mem_iff_lt_colLen.mp h00
    -- a hook with at least three boxes
    have hsize : 4 ≤ ℓ + h := by
      by_contra hcon
      have hle : lam.cells.card ≤ 2 := by
        rcases Nat.lt_or_ge ℓ 2 with h2 | h2
        · have hsub : lam.cells ⊆ {(0, 0), (1, 0)} := by
            rintro ⟨x, y⟩ hd
            rw [mem_cells, hL] at hd
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            omega
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · have hsub : lam.cells ⊆ {(0, 0), (0, 1)} := by
            rintro ⟨x, y⟩ hd
            rw [mem_cells, hL] at hd
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            omega
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      change 3 ≤ lam.cells.card at hm
      omega
    -- the member that belongs to the corner in the first row
    have hrow : 2 ≤ ℓ → ∃ j p q, (∀ x y, (x, y) ∈ ν j ↔ x ≤ p ∧ y ≤ q) ∧
        (∀ j', (∀ d, d ∈ lam ∧ d ≠ (0, ℓ - 1) → d ∈ ν j') → j' = j) ∧
        ((ℓ = 3 ∧ h = 2 ∧ p = 1 ∧ q = 1) ∨ (ℓ = 2 ∧ p = h ∧ q = 0)) := by
      intro hℓ2
      have hcor : lam.IsRemovable (0, ℓ - 1) := by
        refine ⟨(hL _ _).2 (Or.inl ⟨rfl, by omega⟩), fun hc => ?_, fun hc => ?_⟩
        · rw [hL] at hc
          omega
        · rw [hL] at hc
          omega
      obtain ⟨j, ⟨p, q⟩, hc, hE, huniq⟩ := hB _ hcor
      obtain ⟨hne, -, -⟩ := hS j _ _ hc hcor hE
      refine ⟨j, p, q, hR j _ hc, huniq, ?_⟩
      refine hook_rectangle_aux (fun x y => (x, y) ∈ lam) (fun x y => (x, y) ∈ ν j) ℓ h p q hℓ2
        hh1 hL (hR j _ hc) (fun x y => ?_) (fun e => hne (Prod.ext e.1 e.2))
      have := hE (x, y)
      simpa only [ne_eq, Prod.mk.injEq] using this
    -- the member that belongs to the corner in the first column
    have hcol : 2 ≤ h → ∃ j p q, (∀ x y, (x, y) ∈ ν j ↔ x ≤ p ∧ y ≤ q) ∧
        (∀ j', (∀ d, d ∈ lam ∧ d ≠ (h - 1, 0) → d ∈ ν j') → j' = j) ∧
        ((h = 3 ∧ ℓ = 2 ∧ q = 1 ∧ p = 1) ∨ (h = 2 ∧ q = ℓ ∧ p = 0)) := by
      intro hh2
      have hcor : lam.IsRemovable (h - 1, 0) := by
        refine ⟨(hL _ _).2 (Or.inr ⟨rfl, by omega⟩), fun hc => ?_, fun hc => ?_⟩
        · rw [hL] at hc
          omega
        · rw [hL] at hc
          omega
      obtain ⟨j, ⟨p, q⟩, hc, hE, huniq⟩ := hB _ hcor
      obtain ⟨hne, -, -⟩ := hS j _ _ hc hcor hE
      refine ⟨j, p, q, hR j _ hc, huniq, ?_⟩
      refine hook_rectangle_aux (fun x y => (y, x) ∈ lam) (fun x y => (y, x) ∈ ν j) h ℓ q p hh2
        hℓ1 (fun x y => (hL y x).trans or_comm) (fun x y => (hR j _ hc y x).trans and_comm)
        (fun x y => ?_) (fun e => hne (Prod.ext e.2 e.1))
      have := hE (y, x)
      simp only [ne_eq, Prod.mk.injEq] at this
      rw [and_comm (a := x = q), and_comm (a := x = 0)]
      exact this
    have hℓ2 : 2 ≤ ℓ := by
      by_contra hcon
      obtain ⟨-, -, -, -, -, hx⟩ := hcol (by omega)
      omega
    have hh2 : 2 ≤ h := by
      by_contra hcon
      obtain ⟨-, -, -, -, -, hx⟩ := hrow hℓ2
      omega
    obtain ⟨j₂, p, q, hN₂, hu₂, hx₂⟩ := hrow hℓ2
    obtain ⟨j₁, p', q', hN₁, hu₁, hx₁⟩ := hcol hh2
    have hne12 : ν j₁ ≠ ν j₂ := by
      intro heq
      have e1 := (hN₂ p' q').1 (heq ▸ (hN₁ p' q').2 ⟨le_rfl, le_rfl⟩)
      have e2 := (hN₁ p q).1 (heq ▸ (hN₂ p q).2 ⟨le_rfl, le_rfl⟩)
      omega
    have hall : ∀ j, j = j₁ ∨ j = j₂ := by
      intro j
      obtain ⟨c, hc⟩ := hcorner j
      obtain ⟨⟨x, y⟩, hc', hE⟩ := hA j c hc
      have hxy : (x = 0 ∧ y = ℓ - 1) ∨ (x = h - 1 ∧ y = 0) := by
        obtain ⟨m1, m2, m3⟩ := hc'
        rw [hL] at m1 m2 m3
        omega
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (hu₂ j fun d hd => ((hE d).2 hd).1)
      · exact Or.inl (hu₁ j fun d hd => ((hE d).2 hd).1)
    have hcard4 : lam.card ≤ 4 := by
      have hsub : lam.cells ⊆ {(0, 0), (0, 1), (1, 0), (2 * (h - 2), 2 * (ℓ - 2))} := by
        rintro ⟨x, y⟩ hd
        rw [mem_cells, hL] at hd
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_four
    refine ⟨hcard4, j₁, j₂, hne12, hall, ?_⟩
    have hcases : (ℓ = 2 ∧ h = 2 ∧ p = 2 ∧ q = 0 ∧ p' = 0 ∧ q' = 2) ∨
        (ℓ = 3 ∧ h = 2 ∧ p = 1 ∧ q = 1 ∧ p' = 0 ∧ q' = 3) ∨
        (ℓ = 2 ∧ h = 3 ∧ p = 3 ∧ q = 0 ∧ p' = 1 ∧ q' = 1) := by
      omega
    rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine Or.inl ⟨eq_ofRowLens_of_forall_mem _ fun x y => ?_,
        eq_ofRowLens_of_forall_mem _ fun x y => ?_, eq_ofRowLens_of_forall_mem _ fun x y => ?_⟩
      · rw [hL]
        rcases x with _ | _ | x <;> simp
        omega
      · rw [hN₁]
        rcases x with _ | x <;> simp
        omega
      · rw [hN₂]
        rcases x with _ | _ | _ | x <;> simp
    · refine Or.inr (Or.inl ⟨eq_ofRowLens_of_forall_mem _ fun x y => ?_,
        eq_ofRowLens_of_forall_mem _ fun x y => ?_, eq_ofRowLens_of_forall_mem _ fun x y => ?_⟩)
      · rw [hL]
        rcases x with _ | _ | x <;> simp
        omega
      · rw [hN₁]
        rcases x with _ | x <;> simp
        omega
      · rw [hN₂]
        rcases x with _ | _ | x <;> simp <;> omega
    · refine Or.inr (Or.inr ⟨eq_ofRowLens_of_forall_mem _ fun x y => ?_,
        eq_ofRowLens_of_forall_mem _ fun x y => ?_, eq_ofRowLens_of_forall_mem _ fun x y => ?_⟩)
      · rw [hL]
        rcases x with _ | _ | _ | x <;> simp
        omega
      · rw [hN₁]
        rcases x with _ | _ | x <;> simp <;> omega
      · rw [hN₂]
        rcases x with _ | _ | _ | _ | x <;> simp

end YoungDiagram
