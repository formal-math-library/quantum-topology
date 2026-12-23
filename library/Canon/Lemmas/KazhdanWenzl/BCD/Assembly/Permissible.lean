/-
The diagrams of the classical groups.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Corners

/-!
# The diagrams of the orthogonal and the symplectic groups

* `TubaWenzl.mem_permissibleOrthogonal_of_le`, `TubaWenzl.mem_permissibleSymplectic_of_le`: the
  sets are closed under taking smaller diagrams.
* `TubaWenzl.two_mem_permissibleOrthogonal`, `TubaWenzl.two_mem_permissibleSymplectic`: they
  contain the diagrams with two boxes.
-/

namespace TubaWenzl

/-- The diagrams of the orthogonal group are closed under taking smaller diagrams. -/
theorem mem_permissibleOrthogonal_of_le {N : ℕ} :
    ∀ μ ∈ permissibleOrthogonal N, ∀ ν ≤ μ, ν ∈ permissibleOrthogonal N := fun μ hμ ν hν => by
  have h0 := colLen_mono hν 0
  have h1 := colLen_mono hν 1
  show ν.colLen 0 + ν.colLen 1 ≤ N
  exact (Nat.add_le_add h0 h1).trans hμ

/-- The diagrams of the symplectic group are closed under taking smaller diagrams. -/
theorem mem_permissibleSymplectic_of_le {N : ℕ} :
    ∀ μ ∈ permissibleSymplectic N, ∀ ν ≤ μ, ν ∈ permissibleSymplectic N := fun _ hμ _ hν =>
  (colLen_mono hν 0).trans hμ

/-- A column of a diagram is not longer than its number of boxes. -/
theorem colLen_add_colLen_le (μ : YoungDiagram) : μ.colLen 0 + μ.colLen 1 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card, YoungDiagram.colLen_eq_card, ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset
      (fun c hc => YoungDiagram.mem_cells _ |>.2 (YoungDiagram.mem_col_iff.1 hc).1)
      fun c hc => YoungDiagram.mem_cells _ |>.2 (YoungDiagram.mem_col_iff.1 hc).1)
  · refine Finset.disjoint_left.2 fun c hc hc' => ?_
    have e := (YoungDiagram.mem_col_iff.1 hc).2
    have e' := (YoungDiagram.mem_col_iff.1 hc').2
    omega

/-- The diagrams with two boxes belong to every orthogonal group with `2 ≤ N`. -/
theorem two_mem_permissibleOrthogonal {N : ℕ} (hN : 2 ≤ N) :
    twoRow ∈ permissibleOrthogonal N ∧ twoCol ∈ permissibleOrthogonal N :=
  ⟨(colLen_add_colLen_le _).trans (le_trans (by decide) hN),
    (colLen_add_colLen_le _).trans (le_trans (by decide) hN)⟩

/-- The diagrams with two boxes belong to every symplectic group with `2 ≤ N`. -/
theorem two_mem_permissibleSymplectic {N : ℕ} (hN : 2 ≤ N) :
    twoRow ∈ permissibleSymplectic N ∧ twoCol ∈ permissibleSymplectic N :=
  ⟨(Nat.le_add_right _ _).trans (two_mem_permissibleOrthogonal hN).1,
    (Nat.le_add_right _ _).trans (two_mem_permissibleOrthogonal hN).2⟩

end TubaWenzl
