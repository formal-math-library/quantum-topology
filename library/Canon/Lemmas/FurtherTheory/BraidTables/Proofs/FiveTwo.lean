/-
The complex of a braid whose closure is the knot `5₂`, as a table.
-/
import Canon.Lemmas.FurtherTheory.BraidComplexPair.Proofs.FiveTwo
import Canon.Lemmas.FurtherTheory.BraidTables.FiveTwo

/-!
# The knot `5₂` in a table of 48 tetrahedra

## Main results

* `FurtherTheory.BraidTables.exists_homeomorph_fiveTwoGluing`: the pair of the sphere and the
  knot is the glued space of the table with its marked edges.
-/

noncomputable section

open TuraevViro QuantumHyperbolic QuantumHyperbolic.BraidComplex
open scoped Manifold

namespace FurtherTheory.BraidTables

/-- **The pair of the sphere and the knot `5₂`** is the glued space of the table with its
marked edges. -/
theorem exists_homeomorph_fiveTwoGluing
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFiveTwo K) :
    ∃ ψ : fiveTwoGluing.Space ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ '' fiveTwoGluing.markedSet = K.carrier := by
  obtain ⟨φ, hφ⟩ := BraidComplexPair.exists_linkSet_fiveTwo hK
  exact hφ ▸ exists_homeomorph_of_linkSet φ

end FurtherTheory.BraidTables

end
