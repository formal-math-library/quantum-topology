import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Models
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.OneHandle

/-!
# The absolute grading from the models

The degree of a family of models has the laws of the moves and of the handles (Ozsváth and Szabó,
*Holomorphic triangles and invariants for smooth four-manifolds*, Theorem 7.1), so it gives an
absolute grading where `HF⁺` of torsion structures does not vanish.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isMoveDegree`: **the degree.**
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isAbsoluteGrading_of_hasNonzeroPlus`:
  **the grading.** -/

open FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- **A degree with the laws of the moves and of two- and one-handles** exists. -/
theorem exists_isMoveDegree :
    ∃ δ : PointedDegree, IsMoveDegree δ ∧ HasTwoHandleLaw δ ∧ HasOneHandleLaw δ := by
  obtain ⟨Ms, h⟩ := exists_isGradingFamily
  have hδ := isMoveDegree_modelDegree h
  exact ⟨_, hδ, hasTwoHandleLaw_modelDegree h, hasOneHandleLaw hδ (hasTwoHandleLaw_modelDegree h)⟩

/-- **An absolute grading exists** where `HF⁺` of torsion structures does not vanish. -/
theorem exists_isAbsoluteGrading_of_hasNonzeroPlus (hne : HasNonzeroPlus) :
    ∃ deg : DegreeFamily, IsAbsoluteGrading deg := by
  obtain ⟨δ, hδ, htwo, hone⟩ := exists_isMoveDegree
  exact exists_isAbsoluteGrading hδ htwo hone hne

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
