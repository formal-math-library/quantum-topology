/-
The two smallest label sets with two columns.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.EqualEigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.LabelTrace
import Canon.Lemmas.KazhdanWenzl.BCD.Symmetry.Transport

/-!
# The smallest label sets with two columns

The ortho-symplectic label set with parameters `3`, `2` and the symplectic one with parameters
`2`, `2` have six diagrams. If the double braiding of the object `X` of one box with itself is a
scalar `σ` with `σ ^ 2 = 1` and `(l δ) ^ 2 = e σ`, `l` the eigenvalue on the unit object and `δ`
the loop value, then the braided traces of the six labels satisfy six linear equations, which
have no solution for `e = 4` and `e = 16`.

* `TubaWenzl.IsBoxRuleLabelling.false_of_scalar_monodromy`: this contradiction.
* `TubaWenzl.IsBoxRuleLabelling.eigenvalue_ne_of_small`: the eigenvalues on `[2]` and `[1, 1]`
  differ.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat YoungDiagram

namespace TubaWenzl

universe w v u

/-- A diagram of at most two columns is given by the lengths of these columns. -/
theorem eq_of_colLen_eq {μ ν : YoungDiagram} (hμ : μ.rowLen 0 ≤ 2) (hν : ν.rowLen 0 ≤ 2)
    (h0 : μ.colLen 0 = ν.colLen 0) (h1 : μ.colLen 1 = ν.colLen 1) : μ = ν := by
  have hout : ∀ {lam : YoungDiagram} {i j : ℕ}, lam.rowLen 0 ≤ 2 → (i, j + 2) ∉ lam :=
    fun {lam i j} h hm => by
      have := mem_iff_lt_rowLen.1 hm
      have := lam.rowLen_anti 0 i (Nat.zero_le i)
      omega
  refine YoungDiagram.ext (Finset.ext ?_)
  rintro ⟨i, _ | _ | j⟩ <;> rw [mem_cells, mem_cells]
  · rw [mem_iff_lt_colLen, mem_iff_lt_colLen, h0]
  · rw [mem_iff_lt_colLen, mem_iff_lt_colLen, h1]
  · exact iff_of_false (hout hμ) (hout hν)

/-- The six diagrams of a smallest label set with two columns: the empty diagram, one box, `[2]`,
`[1, 1]`, `[2, 1]` and the diagram `T`. -/
def smallShapes (T : YoungDiagram) : Fin 6 → YoungDiagram :=
  ![⊥, oneBox, twoRow, twoCol, ofRowLens [2, 1] (by decide), T]

/-- Adjacency of diagrams, read off their cells. -/
theorem adjacent_iff_cells {μ ν : YoungDiagram} :
    Adjacent μ ν ↔ μ.cells ⊆ ν.cells ∧ ν.cells.card = μ.cells.card + 1 ∨
      ν.cells ⊆ μ.cells ∧ μ.cells.card = ν.cells.card + 1 := by
  simp only [Adjacent, cells_subset_iff, YoungDiagram.card]

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C]
  {o : Bool} {N : ℕ} {Y : YoungDiagram → C}

namespace IsBoxRuleLabelling

omit [CharZero k] [IsAlgClosed k] in
/-- The linear equations of the one-box rule on six labels. -/
theorem exists_smallTrace (h : IsBoxRuleLabelling (labelSet o false N 2) Y)
    [ExactPairing (Y oneBox) (Y oneBox)] {σ l δ : k} (hσ : σ ^ 2 = 1)
    (hsq : (β_ (Y oneBox) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      σ • 𝟙 (Y oneBox ⊗ Y oneBox))
    (hl : η_ (Y oneBox) (Y oneBox) ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      l • η_ (Y oneBox) (Y oneBox))
    (hd : η_ (Y oneBox) (Y oneBox) ≫ ε_ (Y oneBox) (Y oneBox) = δ • 𝟙 (𝟙_ C))
    (sh : Fin 6 → YoungDiagram) (hsh : ∀ i j, (sh i).cells = (sh j).cells → i = j)
    (hin : ∀ i, ((sh i).col 0).card + (if o then ((sh i).col 1).card else 0) ≤ N ∧
      ((sh i).row 0).card ≤ 2)
    (hcover : ∀ a ≤ N, ∀ b ≤ a, b ≤ N → a + (if o then b else 0) ≤ N →
      ∃ i, ((sh i).col 0).card = a ∧ ((sh i).col 1).card = b)
    (h0 : sh 0 = ⊥) (nb : Fin 6 → Finset (Fin 6))
    (hnb : ∀ i j, j ∈ nb i ↔
      ((sh i).cells ⊆ (sh j).cells ∧ (sh j).cells.card = (sh i).cells.card + 1 ∨
        (sh j).cells ⊆ (sh i).cells ∧ (sh i).cells.card = (sh j).cells.card + 1)) :
    ∃ D : Fin 6 → k, D 0 = 1 ∧
      ∀ i, (σ ^ (sh i).card)⁻¹ * l * δ * D i = ∑ j ∈ nb i, D j := by
  classical
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  obtain ⟨D, hD0, hD⟩ := exists_labelTrace h
    (IsConnectedBelow.of_le mem_labelSet_of_le) hσ0 hsq hl hd
  have hinj : Function.Injective sh := fun i j e => hsh i j (congrArg YoungDiagram.cells e)
  have hrow : ∀ i, (sh i).rowLen 0 ≤ 2 := fun i => by
    rw [rowLen_eq_card]
    exact (hin i).2
  have hmem : ∀ ν, ν ∈ labelSet o false N 2 ↔ ∃ i, sh i = ν := fun ν => by
    constructor
    · rintro ⟨hc, hr⟩
      have hb := ν.colLen_anti 0 1 (Nat.zero_le 1)
      obtain ⟨i, e0, e1⟩ := hcover _ (le_of_add_le_left hc) _ hb
        (hb.trans (le_of_add_le_left hc)) hc
      refine ⟨i, eq_of_colLen_eq (hrow i) (by simpa using hr) ?_ ?_⟩ <;> rw [colLen_eq_card]
      exacts [e0, e1]
    · rintro ⟨i, rfl⟩
      refine ⟨?_, by simpa using hrow i⟩
      rw [colLen_eq_card, colLen_eq_card]
      exact (hin i).1
  refine ⟨fun i => D (sh i), by simpa [h0] using hD0, fun i => ?_⟩
  refine (hD _ ((hmem _).2 ⟨i, rfl⟩) ((nb i).map ⟨sh, hinj⟩) fun ν => ?_).trans
    (Finset.sum_map _ _ _)
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hmem _).2 ⟨j, rfl⟩, adjacent_iff_cells.2 ((hnb i j).1 hj)⟩
  · rintro ⟨hν, hadj⟩
    obtain ⟨j, rfl⟩ := (hmem ν).1 hν
    exact ⟨j, (hnb i j).2 (adjacent_iff_cells.1 hadj), rfl⟩

omit [IsAlgClosed k] in
/-- **No scalar double braiding on the two smallest label sets with two columns** with
`(l δ) ^ 2 = 4 σ` or `(l δ) ^ 2 = 16 σ`. -/
theorem false_of_scalar_monodromy (h : IsBoxRuleLabelling (labelSet o false N 2) Y)
    (hsmall : o = true ∧ N = 3 ∨ o = false ∧ N = 2)
    [ExactPairing (Y oneBox) (Y oneBox)] {σ l δ e : k} (hσ : σ ^ 2 = 1)
    (hc : (l * δ) ^ 2 = e * σ) (he : e = 4 ∨ e = 16)
    (hsq : (β_ (Y oneBox) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      σ • 𝟙 (Y oneBox ⊗ Y oneBox))
    (hl : η_ (Y oneBox) (Y oneBox) ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      l • η_ (Y oneBox) (Y oneBox))
    (hd : η_ (Y oneBox) (Y oneBox) ≫ ε_ (Y oneBox) (Y oneBox) = δ • 𝟙 (𝟙_ C)) : False := by
  have hs : σ⁻¹ = σ := inv_eq_of_mul_eq_one_left (by linear_combination hσ)
  rcases hsmall with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let sh := smallShapes (ofRowLens [1, 1, 1] (by decide))
    obtain ⟨D, h0, hD⟩ := exists_smallTrace h hσ hsq hl hd sh (by decide) (by decide) (by decide)
      rfl ![{1}, {0, 2, 3}, {1, 4}, {1, 4, 5}, {2, 3}, {3}] (by decide)
    have e0 := hD 0
    have e1 := hD 1
    have e2 := hD 2
    have e3 := hD 3
    have e4 := hD 4
    have e5 := hD 5
    rw [show (sh 0).card = 0 from rfl] at e0
    rw [show (sh 1).card = 1 from rfl] at e1
    rw [show (sh 2).card = 2 from rfl] at e2
    rw [show (sh 3).card = 2 from rfl] at e3
    rw [show (sh 4).card = 3 from rfl] at e4
    rw [show (sh 5).card = 3 from rfl] at e5
    simp [h0, pow_succ, hs, hσ] at e0 e1 e2 e3 e4 e5
    have s1 : D 2 + D 3 = e - 1 := by grind
    have s2 : e * D 2 = e + (D 2 + D 3) := by grind
    have s3 : e * D 3 = e + (D 2 + D 3) + D 3 := by grind
    rcases he with rfl | rfl <;> grind
  · let sh := smallShapes (ofRowLens [2, 2] (by decide))
    obtain ⟨D, h0, hD⟩ := exists_smallTrace h hσ hsq hl hd sh (by decide) (by decide) (by decide)
      rfl ![{1}, {0, 2, 3}, {1, 4}, {1, 4}, {2, 3, 5}, {4}] (by decide)
    have e0 := hD 0
    have e1 := hD 1
    have e2 := hD 2
    have e3 := hD 3
    have e4 := hD 4
    have e5 := hD 5
    rw [show (sh 0).card = 0 from rfl] at e0
    rw [show (sh 1).card = 1 from rfl] at e1
    rw [show (sh 2).card = 2 from rfl] at e2
    rw [show (sh 3).card = 2 from rfl] at e3
    rw [show (sh 4).card = 3 from rfl] at e4
    rw [show (sh 5).card = 4 from rfl] at e5
    simp [h0, pow_succ, hs, hσ] at e0 e1 e2 e3 e4 e5
    have s1 : D 2 + D 3 = e - 1 := by grind
    have s2 : e * D 2 = e + (D 2 + D 3 + D 5) := by grind
    have s3 : e * D 5 = D 2 + D 3 + D 5 := by grind
    rcases he with rfl | rfl <;> grind

variable [IsSemisimple C]

/-- **The eigenvalues on `[2]` and `[1, 1]` differ** on the two smallest label sets. -/
theorem eigenvalue_ne_of_small (h : IsBoxRuleLabelling (labelSet o false N 2) Y)
    (hsmall : o = true ∧ N = 3 ∨ o = false ∧ N = 2) (h₂ : twoRow ∈ labelSet o false N 2)
    (h₁₁ : twoCol ∈ labelSet o false N 2) {a b c : k}
    (he : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c) : a ≠ b := by
  rintro rfl
  have hs := hasThreeSummandSquare k h h₂ h₁₁
  obtain ⟨p⟩ := hs.nonempty_exactPairing k
  let := p
  obtain ⟨ha4, hl, hd, hsq⟩ := hs.scalars_of_equal k he.1.2 he.2.1.2 he.2.2.2
  exact false_of_scalar_monodromy h hsmall (σ := a ^ 2) (e := 4)
    (by linear_combination ha4) (by linear_combination 4 * a ^ 2 * ha4) (Or.inl rfl) hsq hl hd

end IsBoxRuleLabelling

end TubaWenzl
