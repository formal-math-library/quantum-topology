/-
The pair of the knot 5₂ and its H-triangulation.
-/
import Canon.Lemmas.FurtherTheory.BraidTables.Proofs.FiveTwo
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FiveTwo

/-!
# The pair of the knot 5₂ and its H-triangulation

## Main results

* `FurtherTheory.TriangulationSigns.isGluedPair_fiveTwo`
-/

open scoped Manifold

namespace FurtherTheory.TriangulationSigns

/-- **The H-triangulation of the knot `5₂`** is glued to the pair of the sphere and
the knot. -/
theorem isGluedPair_fiveTwo
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFiveTwo K) :
    IsGluedPair fiveTwoHTriangulation K.carrier
      (fiveTwoHTriangulation.edge (0 : Fin 4) ⟨{2, 3}, rfl⟩) := by
  obtain ⟨ψ, hψ⟩ := BraidTables.exists_homeomorph_fiveTwoGluing hK
  exact hψ ▸ isGluedPair_of_fiveTwoGluing ψ

end FurtherTheory.TriangulationSigns
