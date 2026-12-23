/-
The universal R-matrix of the Drinfeld double of a finite group over a power series ring.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.GroupDouble
import Canon.Lemmas.Hopf.DoubleOfGroup.Braided
import Canon.Lemmas.Hopf.RMatrix

/-!
# The universal R-matrix of the double of a finite group

The element `∑ δ_g ⊗̂ g` is a universal R-matrix of the double `D(G)` over `k⟦X⟧`.

## Main result

* `Hadic.GroupDouble.isUniversalRMatrix`.
-/

open PowerSeries TensorProduct

namespace Hadic.GroupDouble

variable (k : Type*) [CommRing k] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The element `∑ δ_g ⊗̂ g` is a universal R-matrix of the double `D(G)`. -/
theorem isUniversalRMatrix : IsUniversalRMatrix k (comul k G) (rMatrix k G) := by
  have hR := HopfAlgebra.GroupDouble.isUniversalRMatrix_rMatrix (k := k⟦X⟧) (G := G)
  refine ⟨hR.isUnit.map _, fun x => ?_, ?_, ?_⟩
  · exact (map_mul (toCompletion k _) _ _).symm.trans
      ((congrArg (toCompletion k _) (hR.mul_comul x)).trans (map_mul (toCompletion k _) _ _))
  · exact (congrArg (toCompletion k _) (hR.map_comp_comulAlgHom_id (toCompletion k _))).trans
      (map_mul (toCompletion k _) _ _)
  · exact (congrArg (toCompletion k _) (hR.map_id_comp_comulAlgHom (toCompletion k _))).trans
      (map_mul (toCompletion k _) _ _)

end Hadic.GroupDouble
