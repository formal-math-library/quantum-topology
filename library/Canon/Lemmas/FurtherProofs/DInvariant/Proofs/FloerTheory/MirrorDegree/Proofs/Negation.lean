import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Step

/-!
# The correction term of the reversed manifold

The mirror defect of an absolute grading is a defect, and the vanishing of a defect spreads from
surface to surface, so it vanishes. So the mirror diagram of a rational homology sphere has the
opposite degrees, and `d(-Y, t) = -d(Y, t)`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.deg_mirrored_eq_neg`: the degrees of the mirror
  diagrams;
* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.isCorrectionTermModTwo_neg`: `d(-Y, t) = -d(Y,
  t)`. -/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.Reversal FurtherProofs.DInvariant.HeegaardFloer.Reversal
  FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorDegree

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The degrees of the mirror diagrams are the opposite ones**, granted the towers. -/
theorem deg_mirrored_eq_neg (hinf : HaveInfinityTowers) {deg : DegreeFamily}
    (hdeg : IsAbsoluteGrading deg) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {t : Manifold.VectorFieldClass (𝓡 3) Y}
    {x : D.Generator} (hx : x ∈ D.spinGenerators t) :
    deg (mirroredDiagram D) (mirroredGenerator D x) = -deg D x :=
  have hf := isDefect_mirrorDefect hdeg hinf (isKeptByTwoHandles_mirrorDefect hdeg)
  eq_neg_of_add_eq_zero_left (eq_zero_of_spreadsInGenus hf
    (spreadsInGenus_of_spreadsAlong (spreadsAlong_of_isDefect hf)) o hY D hg t x hx)

/-- **The correction term of the reversed manifold** is the negative one, granted the same. -/
theorem isCorrectionTermModTwo_neg (hinf : HaveInfinityTowers)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {t : Manifold.VectorFieldClass (𝓡 3) Y} {d : ℚ} (hd : IsCorrectionTermModTwo o t d) :
    IsCorrectionTermModTwo (-o) t (-d) := by
  have := Manifold.metrizableSpace (𝓡 3) Y
  obtain ⟨deg, hdeg⟩ := hd.2.1
  obtain ⟨⟨D, hg, -⟩, -⟩ := hd.2.2 deg hdeg
  exact CorrectionTerm.isCorrectionTermModTwo_of_bottom hY
    (fun _ _ h h' D hg => agree_of_isAbsoluteGrading (-o) hY t h h' D hg) hdeg
    (D := mirroredDiagram D) hg (holdsForGenericPath_bottom_mirrored hY D hg
      (fun _ hx => deg_mirrored_eq_neg hinf hdeg hY D hg hx) (hinf D t hY hg)
      (CorrectionTerm.holdsForGenericPath_bottom hY hdeg D hg hd))

end FurtherProofs.DInvariant.FloerTheory.MirrorDegree

end
