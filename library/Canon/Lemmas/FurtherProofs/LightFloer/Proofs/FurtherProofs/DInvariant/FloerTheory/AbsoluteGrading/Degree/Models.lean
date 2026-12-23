/-
Lemmas of `Models`, with lighter imports.
-/
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Action
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Exists
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.MoveDegree

/-!
# A family of models

The lemmas of `DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Models`
that the proofs of the Floer groups use.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isGradingFamily'`
-/

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **A family of models** with round discs whose symmetries act on tethers. -/
theorem exists_isGradingFamily' : ∃ Ms : GradingModels, IsGradingFamily' Ms := by
  choose M hM using exists_gradingModel
  exact ⟨M, fun n hn => ⟨(hM n hn).2, (hM n hn).1.some.isTetherAction⟩⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
