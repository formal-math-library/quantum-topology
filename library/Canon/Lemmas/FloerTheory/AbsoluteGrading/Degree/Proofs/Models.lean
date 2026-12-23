/-
A family of models for the grading.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Drawn.Action
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Exists
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.MoveDegree

/-!
# A family of models

In every positive genus the model with a drawn reading and a round disc serves: its symmetries act
on tethers through the reading.

## Main results

* `FloerTheory.AbsoluteGrading.exists_isGradingFamily`: the family.
-/

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- **A family of models** with round discs whose symmetries act on tethers. -/
theorem exists_isGradingFamily : ∃ Ms : GradingModels, IsGradingFamily Ms := by
  choose M hM using exists_gradingModel
  exact ⟨M, fun n hn => ⟨(hM n hn).2, (hM n hn).1.some.isTetherAction⟩⟩

end FloerTheory.AbsoluteGrading

end
