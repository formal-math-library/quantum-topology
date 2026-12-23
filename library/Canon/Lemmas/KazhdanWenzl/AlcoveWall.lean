/-
Alcove diagrams on the wall of the alcove, and the induction over them.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.FullColumns

/-!
# The wall of the alcove

An alcove diagram (`KazhdanWenzl.Alc n l m`: at most `n` rows, the first row exceeding the
`n`-th by at most `l - n`) lies on the wall of the alcove when the first row exceeds the `n`-th
by exactly `l - n`: a cell added to its first row leads out of the alcove.

* `KazhdanWenzl.Alc.IsWall`: the diagrams on the wall.
* `KazhdanWenzl.Alc.exists_edge_of_rowLen_succ_lt`: the last cell of a row `r` with
  `1 ≤ r ≤ n - 2` (rows counted from `0`) that is longer than the next row can be removed from
  an alcove diagram; the rows `0` and `n - 1` do not change, so the diagram stays on the wall
  if it was there.
* `KazhdanWenzl.Alc.wall_induction`: a property of the paths to the diagrams on the wall holds
  for all of them as soon as it does not depend on the path to a diagram, holds for one path to
  each diagram whose rows `1, …, n - 1` are equal, and passes from a path to a diagram on the
  wall to its continuation by a cell in a row `r` with `1 ≤ r ≤ n - 2`.
-/

namespace KazhdanWenzl

open YoungDiagram

namespace Alc

variable {n l : ℕ}

/-- An alcove diagram lies on the wall of the alcove when its first row exceeds its `n`-th row
by exactly `l - n`. -/
def IsWall {m : ℕ} (μ : Alc n l m) : Prop :=
  μ.1.1.rowLen 0 = μ.1.1.rowLen (n - 1) + (l - n)

/-- From an alcove diagram, the last cell of a row `r` with `1 ≤ r` and `r + 1 < n` that is
longer than the next row can be removed: the result is an alcove diagram with the same rows
except the row `r`, which is shorter by one cell. -/
theorem exists_edge_of_rowLen_succ_lt {m : ℕ} (μ : Alc n l (m + 1)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r + 1 < n) (hr : μ.1.1.rowLen (r + 1) < μ.1.1.rowLen r) :
    ∃ κ : Alc n l m, edge n l m κ μ ∧ μ.1.1.rowLen r = κ.1.1.rowLen r + 1 ∧
      ∀ i, i ≠ r → μ.1.1.rowLen i = κ.1.1.rowLen i := by
  set ν := μ.1.1 with hν
  have hcard : ν.cells.card = m + 1 := μ.1.2.1
  set c : ℕ × ℕ := (r, ν.rowLen r - 1) with hc
  have hmem : c ∈ ν := by
    rw [hc, mem_iff_lt_rowLen]
    omega
  have h₁ : (c.1 + 1, c.2) ∉ ν := by
    rw [hc, mem_iff_lt_rowLen]
    simp only
    omega
  have h₂ : (c.1, c.2 + 1) ∉ ν := by
    rw [hc, mem_iff_lt_rowLen]
    simp only
    omega
  have hle : ν.eraseCell c h₁ h₂ ≤ ν :=
    YoungDiagram.cells_subset_iff.mp (Finset.erase_subset _ _)
  have hmem_iff : ∀ x : ℕ × ℕ, x ∈ ν.eraseCell c h₁ h₂ ↔ x ≠ c ∧ x ∈ ν := fun x => by
    rw [← mem_cells, ← mem_cells]
    exact Finset.mem_erase
  refine ⟨mk' (ν.eraseCell c h₁ h₂) ?_ (fun h => ?_) (fun c' hc' => ?_), hle, ?_, fun i hi => ?_⟩
  · have h := Finset.card_erase_add_one ((mem_cells _).2 hmem)
    change (ν.cells.erase c).card = m
    omega
  · exact absurd (μ.fst_lt (hle h)) (lt_irrefl n)
  · refine (hmem_iff _).2 ⟨fun h => ?_, μ.mem_of_mem (hle hc')⟩
    have h3 : n - 1 = r := congrArg Prod.fst h
    omega
  · rw [mk'_val]
    have h : (ν.eraseCell c h₁ h₂).rowLen r = ν.rowLen r - 1 :=
      rowLen_eq_of_forall_mem_iff fun j => by
        rw [hmem_iff, mem_iff_lt_rowLen, hc, Ne, Prod.mk.injEq]
        omega
    omega
  · rw [mk'_val]
    refine (rowLen_eq_of_forall_mem_iff fun j => ?_).symm
    rw [hmem_iff, mem_iff_lt_rowLen, hc, Ne, Prod.mk.injEq]
    tauto

/-- An alcove diagram whose rows `1, …, n - 1` are not all equal has a row `r` with `1 ≤ r`
and `r + 1 < n` that is longer than the next row. -/
theorem exists_rowLen_succ_lt {m : ℕ} (μ : Alc n l m)
    (h : ¬ ∀ i, 1 ≤ i → i < n → μ.1.1.rowLen i = μ.1.1.rowLen (n - 1)) :
    ∃ r, 1 ≤ r ∧ r + 1 < n ∧ μ.1.1.rowLen (r + 1) < μ.1.1.rowLen r := by
  by_contra hcon
  refine h fun i hi1 hin => ?_
  have key : ∀ d i, 1 ≤ i → i + d = n - 1 → μ.1.1.rowLen i = μ.1.1.rowLen (n - 1) := by
    intro d
    induction d with
    | zero =>
      intro i _ hi
      exact congrArg μ.1.1.rowLen (by omega)
    | succ d ih =>
      intro i hi1 hi
      have h1 : μ.1.1.rowLen i ≤ μ.1.1.rowLen (i + 1) := by
        by_contra hlt
        exact hcon ⟨i, hi1, by omega, by omega⟩
      have h2 := μ.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      rw [← ih (i + 1) (by omega) (by omega)]
      omega
  exact key (n - 1 - i) i hi1 (by omega)

/-- **Induction over the wall of the alcove.** Let `P` be a property of the paths of alcove
diagrams that end on the wall. Suppose that `P` does not depend on the path to a diagram, that
`P` holds for one path to each diagram on the wall whose rows `1, …, n - 1` are equal, and that
`P` passes from a path to a diagram `κ` on the wall to its continuation by a cell added in a row
`r` with `1 ≤ r` and `r + 1 < n`. Then `P` holds for all paths that end on the wall. -/
theorem wall_induction (hn : 2 ≤ n) (hl : n < l)
    {P : ∀ (m : ℕ) (μ : Alc n l m), PieriPath (edge n l) m μ → Prop}
    (h_path : ∀ (m : ℕ) (μ : Alc n l m) (s s' : PieriPath (edge n l) m μ), μ.IsWall →
      P m μ s' → P m μ s)
    (h_base : ∀ (m : ℕ) (μ : Alc n l m), μ.IsWall →
      (∀ i, 1 ≤ i → i < n → μ.1.1.rowLen i = μ.1.1.rowLen (n - 1)) → ∃ s, P m μ s)
    (h_step : ∀ (m : ℕ) (κ : Alc n l m) (μ : Alc n l (m + 1)) (h : edge n l m κ μ)
      (s : PieriPath (edge n l) m κ) (r : ℕ), κ.IsWall → μ.IsWall → 1 ≤ r → r + 1 < n →
      μ.1.1.rowLen r = κ.1.1.rowLen r + 1 → μ.1.1.rowLen 0 = κ.1.1.rowLen 0 →
      P m κ s → P (m + 1) μ ⟨⟨κ, h⟩, s⟩) :
    ∀ (m : ℕ) (μ : Alc n l m), μ.IsWall → ∀ s, P m μ s := by
  intro m
  induction m with
  | zero =>
    intro μ hμ s
    have hbot : μ.1.1 = ⊥ := YoungDiagram.card_eq_zero_iff.1 μ.1.2.1
    have h0 : ∀ i, μ.1.1.rowLen i = 0 := fun i => by
      refine rowLen_eq_of_forall_mem_iff fun j => ?_
      rw [hbot]
      simp [YoungDiagram.notMem_bot]
    obtain ⟨s', hs'⟩ := h_base 0 μ hμ fun i _ _ => by rw [h0, h0]
    exact h_path 0 μ s s' hμ hs'
  | succ m ih =>
    intro μ hμ s
    by_cases hb : ∀ i, 1 ≤ i → i < n → μ.1.1.rowLen i = μ.1.1.rowLen (n - 1)
    · obtain ⟨s', hs'⟩ := h_base (m + 1) μ hμ hb
      exact h_path (m + 1) μ s s' hμ hs'
    · obtain ⟨r, hr1, hr2, hr⟩ := exists_rowLen_succ_lt μ hb
      obtain ⟨κ, hκ, hrow, hrows⟩ := exists_edge_of_rowLen_succ_lt μ hr1 hr2 hr
      have h0 : μ.1.1.rowLen 0 = κ.1.1.rowLen 0 := hrows 0 (by omega)
      have hlast : μ.1.1.rowLen (n - 1) = κ.1.1.rowLen (n - 1) := hrows (n - 1) (by omega)
      have hκw : κ.IsWall := by
        unfold IsWall at hμ ⊢
        omega
      obtain ⟨s₀⟩ := nonempty_pieriPath n l hn hl m κ
      exact h_path (m + 1) μ s ⟨⟨κ, hκ⟩, s₀⟩ hμ
        (h_step m κ μ hκ s₀ r hκw hμ hr1 hr2 hrow h0 (ih κ hκw s₀))

end Alc

end KazhdanWenzl
