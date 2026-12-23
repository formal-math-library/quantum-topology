/-
The correction term over the field with two elements is well defined.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Assembly
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus

/-!
# The correction term over the field with two elements is well defined

Each `Spin^c` structure of a rational homology sphere has exactly one correction term over the field
with two elements.  One absolute grading and one diagram of positive genus are enough to find it: it
is the least degree of a non-zero homogeneous class of `HF⁺` that comes from `HF^∞` there.

## Main results

* `FloerTheory.CorrectionTerm.existsUnique_isCorrectionTermModTwo`: exactly one correction term.
* `FloerTheory.CorrectionTerm.isCorrectionTermModTwo_iff_bottom`: one diagram decides.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

namespace FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The correction term over the field with two elements is well defined**: every `Spin^c`
structure of a rational homology sphere has exactly one. -/
theorem existsUnique_isCorrectionTermModTwo (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) : ∃! d, IsCorrectionTermModTwo o t d := by
  obtain ⟨deg, hdeg⟩ := TorsionNonvanishing.exists_isAbsoluteGrading
  exact existsUnique_modTwo hY hdeg t fun _ _ h h' D hg =>
    GradingAgreement.agree_of_isAbsoluteGrading o hY t h h' D hg

/-- **One diagram decides**: the correction term over the field with two elements is the bottom of
the tower of `HF⁺` in any one absolute grading and diagram of positive genus. -/
theorem isCorrectionTermModTwo_iff_bottom (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {d : ℚ} :
    IsCorrectionTermModTwo o t d ↔ D.HoldsForGenericPath fun J => HasTowerBottom deg D t J d :=
  ⟨holdsForGenericPath_bottom hY hdeg D hg, isCorrectionTermModTwo_of_bottom hY
    (fun _ _ h h' D hg => GradingAgreement.agree_of_isAbsoluteGrading o hY t h h' D hg) hdeg hg⟩

end FloerTheory.CorrectionTerm
