import Canon.Lemmas.FloerApplications.Based.Isotopy.Reduction
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.LocalParameter
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Signs.Finger.Proofs.LocalCount

/-!
# Isotopies keep the hat groups

Small translates and small fingers keep the signed hat groups of an admissible based diagram with
any number of basepoints, so isotopies do, as soon as
signed ends and systems for triangles on admissible triples are given.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.hasSameHatGroups_of_isotopic`: the isotopies.
-/

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis

open FloerAnalysis.Isotopy (IsCircleWitness IsBandFamily bandCurve)

open FarFloer.Based.Isotopy (IsDiagramFamily withCircles IsMoveRelation IsTranslateInvariant
  IsFingerInvariant)

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

variable [Fact ((1 : ℝ≥0∞) ≤ 4)]

/-- **Isotopies keep the hat groups** with any number of basepoints. -/
theorem hasSameHatGroups_of_isotopic (hends : HasHatSignedEnds)
    (hbase₃ : ∀ {N : FarFloer.Based.MultiDiagram 3} (Δ : FarFloer.Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2)
    (hbase₄ : ∀ (N : FarFloer.Based.MultiDiagram 4) (Δ : FarFloer.Based.MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 3)
    {D : BasedDiagram} (hD : D.IsAdmissible)
    {a c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c)
    (hx : CurveFamily.Crosses a c) (hac : (withCircles ha hc hx).IsAdmissible)
    (Ha : IsSmoothCircleIsotopy (range D.w) D.lower a)
    (Hc : IsSmoothCircleIsotopy (range D.w) D.upper c) :
    HasSameHatGroups D (withCircles ha hc hx) := by
  have hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P := fun P hP =>
    ⟨hasHatPartners_self hP, hasHatPartners_self hP⟩
  have hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P := fun P hP =>
    hasHatSquareZero hP
  have hdiffeo := fun (P Q : BasedDiagram) e hP hQ he =>
    hasSameHatGroups_of_isPointedDiffeomorphism hsame
      (fun D₀ D₁ F hD₀ t₀ => Beltrami.Deformation.eventually_hasSameHatGroups F t₀ hD₀)
      P Q e hP hQ he
  have hR : IsMoveRelation HasSameHatGroups := isMoveRelation_hasSameHatGroups hdiffeo
  have htr : IsTranslateInvariant HasSameHatGroups := fun {E} _ _ hc₀ hx₀ hQ hwit hG hoff =>
    Isotopy.eventually_hasSameHatGroups_translate hR hsq
      (Isotopy.hasHatTranslateMaps_of_signedEnds (D := E) hends hbase₄) hc₀ hx₀ hQ hwit hG hoff
  have hfi : IsFingerInvariant HasSameHatGroups := fun {E} Q G b i₀ u₀ q ρ hc₀ hQ hwit hG W =>
    eventually_hasSameHatGroups_finger hsame hsq hc₀ hQ hwit hG W
      (hasHatFingerMaps_of_signedEnds (D := E) hbase₃ hends hQ hwit hG W)
  exact hR.of_isotopic htr hfi hD ha hc hx hac Ha Hc

end FurtherProofs.DInvariant.FarFloer.Based

end
