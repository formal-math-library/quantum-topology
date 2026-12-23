/-
The volume of the collar in its basis.
-/
import Canon.Lemmas.Gauge.KirkKlassen.CollarSign

/-!
# The volume of the collar in its basis
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge

/-- The measure of the standard basis is the volume. -/
theorem collarBasis_addHaar : collarBasis.addHaar = volume := by
  rw [collarBasis, Basis.addHaar_reindex]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume

end Gauge
