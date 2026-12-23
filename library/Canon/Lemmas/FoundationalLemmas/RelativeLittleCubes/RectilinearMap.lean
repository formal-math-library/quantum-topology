import Canon.AlgebraicTopology.LoopSpace.RelativeLittleCubes
import Canon.AlgebraicTopology.Operad.RectilinearCubes

/-!
# The affine maps of the two models of little cubes

The relative little cubes and the rectilinear little cubes operad record an affine map by the
same coefficients.

## Main results

* `FoundationalLemmas.RelativeLittleCubes.affineMap_eq_rectilinearMap`
-/

namespace FoundationalLemmas.RelativeLittleCubes

/-- The map with given coefficients is the same in both models. -/
theorem affineMap_eq_rectilinearMap {n : ℕ} (c : (Fin n → ℝ) × (Fin n → ℝ)) :
    RelLittleCubes.affineMap c = Operad.rectilinearMap c :=
  rfl

end FoundationalLemmas.RelativeLittleCubes
