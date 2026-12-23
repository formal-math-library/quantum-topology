import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.LayoutModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Drawing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.FarChart
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Existence.Standard.Type

/-!
# Models for the grading exist

The standard layout has a chart about infinity that is the inverse of its coordinate, so it
carries a model for the grading, with a drawn reading and a round disc.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_gradingModel`: the existence.
-/

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LineModel in
/-- **A model for the grading exists** in every positive genus, with a drawn reading and a round
disc. -/
theorem exists_gradingModel (n : ℕ) (hn : 0 < n) :
    ∃ M : GradingModel n, Nonempty M.DrawnReading ∧ M.HasRoundDisc := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (lineLayout n).exists_gradingModel (isOfType n) (R₁ := (4 * (n : ℝ) + 4)⁻¹) (by positivity)
    (closedBall_subset_target le_rfl) (fun _ hr _ hx h => mem_cutDomain_of_mem_disc hr hx h)
    (fun _ h0 hr u => norm_coord_rim h0 hr u) (fun _ h0 _ hx h => mem_disc_of_le_norm_coord h0 hx h)
    continuous_stemAt (fun _ _ h => stemAt_of_nonpos h) (fun _ _ h => stemAt_of_one_le h)
    (fun _ _ h => stemAt_ne_infinity h) (fun _ _ h => stemAt_notMem h) interior_range_stemAt
    isTangentTo_stemAt_end arrivesSide_stemAt Complex.I_ne_zero isTangentTo_stemAt_infinity

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
