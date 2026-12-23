import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Planar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Pure
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Action

/-!
# The tether action in a drawn reading

A drawn reading makes the readings of the symmetries planar and those that fix every side move
the tether by framings, so the symmetries act on the tether.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.DrawnReading.isTetherAction`:
  **the action**. -/

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel

open FurtherProofs.DInvariant

/-- **The symmetries of a model with a drawn reading act on the tether.** -/
theorem DrawnReading.isTetherAction {n : ℕ} {M : GradingModel n} (R : M.DrawnReading) :
    IsTetherAction (Symmetry.readingHom M) Symmetry.tetherVector Symmetry.symmetryNumber :=
  Symmetry.isTetherAction R.reading_mem_planarStabilizer R.pure_eq

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel
