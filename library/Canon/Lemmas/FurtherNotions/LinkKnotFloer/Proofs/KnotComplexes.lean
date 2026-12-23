/-
Lemmas only: the diagrams of a knot have equivalent filtered hat complexes.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.FilteredMoves
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.KnotDiagrams

/-!
# Diagrams reached by moves

Let one diagram with two basepoints be admissible and filtered by its second basepoint.  Then so is
every diagram that is reached from it by moves through admissible diagrams, with an equivalent
filtered hat complex.

## Main results

* `FurtherNotions.LinkKnotFloer.IsReference.areEquivalentForAllData`: the hat complexes.
-/

open FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {P : PointedDiagram}
  {p : P.Surface}

/-- **The diagrams of a knot** are filtered, with the filtered hat complex of the reference. -/
theorem IsReference.areEquivalentForAllData (h : IsReference o K P p) {D : PointedDiagram}
    {z : D.Surface} (hk : D.k = 1) (hK : D.IsKnotDiagramOf o (fun _ => z) K) (hD : D.IsAdmissible) :
    IsFiltered ⟨D, {z}⟩ ∧ AreEquivalentForAllData ⟨P, {p}⟩ ⟨D, {z}⟩ := by
  have hmoves := (h.areJoined D z hk hK hD).2
  rw [← Finset.coe_singleton p] at hmoves
  obtain ⟨y, hy, hF, he⟩ := exists_finset_of_admissibleMoves BDC.moveInputs h.isFiltered hmoves
  obtain rfl : y = {z} := Finset.coe_injective (hy.trans (Finset.coe_singleton z).symm)
  exact ⟨hF, he⟩

end FurtherNotions.LinkKnotFloer

end
