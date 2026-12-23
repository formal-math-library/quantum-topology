/-
The classes of the cells form a basis of the cellular chains.
-/
import Canon.Lemmas.CWComplex.CellBallMap
import Canon.Lemmas.CWComplex.CellularBasis

/-!
# The cells as a basis of the cellular chains

* `Published2.CellularIncidence.linearIndependent_cellClass` and
  `Published2.CellularIncidence.top_le_span_cellClass`: the classes of the `n`-cells of a CW complex
  form a basis of the group of cellular `n`-chains.
-/

open Topology Topology.RelCWComplex

namespace Published2.CellularIncidence

variable {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]
  (n : ℕ)

/-- The classes of the `n`-cells of a CW complex are linearly independent. -/
theorem linearIndependent_cellClass :
    LinearIndependent ℤ fun e : cell C n => cellClass ℤ (id : X → X) C n (cellBallMap n e) := by
  obtain ⟨b, hb⟩ := exists_basis_cellularChainComplex_id ℤ C n
  rw [← funext fun e => hb e (cellBallMap n e) fun _ => rfl]
  exact b.linearIndependent

/-- The classes of the `n`-cells of a CW complex span the cellular `n`-chains. -/
theorem top_le_span_cellClass :
    ⊤ ≤ Submodule.span ℤ
      (Set.range fun e : cell C n => cellClass ℤ (id : X → X) C n (cellBallMap n e)) := by
  obtain ⟨b, hb⟩ := exists_basis_cellularChainComplex_id ℤ C n
  rw [← funext fun e => hb e (cellBallMap n e) fun _ => rfl]
  exact b.span_eq.ge

end Published2.CellularIncidence
