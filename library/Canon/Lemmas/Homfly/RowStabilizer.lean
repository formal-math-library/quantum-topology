/-
The permutations that preserve the rows of a diagram with a single row or column.
-/
import Canon.Combinatorics.Young.Diagram
import Mathlib.Data.Fintype.Perm

/-!
# Stabilisers of rows

## Main results

* `Homfly.filter_rowStabilizer_of_row`: for a single row, all permutations.
* `Homfly.filter_rowStabilizer_of_column`: for a single column, the identity alone.
-/

open YoungDiagram Finset

namespace Homfly

/-- All permutations preserve the rows of a diagram with a single row. -/
theorem filter_rowStabilizer_of_row {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n)
    (hμ : ∀ c ∈ μ, c.1 = 0) [DecidablePred fun π => π ∈ μ.rowStabilizer h] :
    Finset.univ.filter (fun π => π ∈ μ.rowStabilizer h) = Finset.univ := by
  have h1 : ∀ a, (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).1 = 0 := fun a => hμ _ (by
    simpa using (μ.readingEquiv h a).2)
  exact Finset.filter_true_of_mem fun π _ a => (h1 _).trans (h1 _).symm

/-- Only the identity preserves the rows of a diagram with a single column. -/
theorem filter_rowStabilizer_of_column {μ : YoungDiagram} {n : ℕ} (h : μ.cells.card = n)
    (hμ : ∀ c ∈ μ, c.2 = 0) [DecidablePred fun π => π ∈ μ.rowStabilizer h] :
    Finset.univ.filter (fun π => π ∈ μ.rowStabilizer h) = {1} := by
  have h2 : ∀ a, (ofLex (μ.readingEquiv h a : ℕ ×ₗ ℕ)).2 = 0 := fun a => hμ _ (by
    simpa using (μ.readingEquiv h a).2)
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hπ => Equiv.ext fun a => ?_, fun hπ => hπ ▸ one_mem _⟩
  exact (μ.readingEquiv h).injective
    (Subtype.ext (ofLex.injective (Prod.ext (hπ a) ((h2 _).trans (h2 _).symm))))

end Homfly
