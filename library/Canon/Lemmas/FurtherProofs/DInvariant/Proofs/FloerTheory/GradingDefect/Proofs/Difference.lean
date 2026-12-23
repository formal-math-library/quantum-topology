import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.DegreeAgreement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingDefect.Defect

/-!
# The difference of two absolute gradings

Two absolute gradings differ on a rational homology sphere by a defect, so they are equal as soon
as defects vanish there.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingDefect.isDefect_sub`: the difference is a defect.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingDefect

variable {deg deg' : DegreeFamily}

/-- **The difference of two absolute gradings is a defect.** -/
theorem isDefect_sub (I : MinusParity.SystemInputs) (hdeg : IsAbsoluteGrading deg)
    (hdeg' : IsAbsoluteGrading deg') :
    IsDefect fun ⦃Y⦄ [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      ⦃o : Manifold.Orientation (𝓡 3) Y⦄ (D : AnalyticDiagram o) x => deg' D x - deg D x where
  eq_of_mem D t hY hg x hx y hy := by
    obtain ⟨δ, hδ⟩ := CorrectionTerm.exists_shift (t := t) hdeg hdeg' hY D hg
    simp only [hδ x hx, hδ y hy, add_sub_cancel_left]
  transport Φ t t' D D' hY hY' hΦ ht hg hg' h y hy :=
    sub_eq_zero.2 (CorrectionTerm.agree_of_agree hdeg hdeg' hY hY' Φ hΦ ht hg hg'
      (fun x hx => (sub_eq_zero.1 (h x hx)).symm) y hy).symm
  sphere D t hg x hx :=
    sub_eq_zero.2 (CorrectionTerm.agree_of_sphere hdeg hdeg' D hg t x hx).symm
  twoHandles {Y} _ _ _ _ _ {Y'} _ _ _ _ _ {o o'} D D' t t' e h c n x y θ p ψ r F hY hY' hx hy hg
      he _ hc hp hT hθ hF hr := by
    have htt := hasTorsionChernClass_of_isRationalHomologySphere o hY t
    have htt' := hasTorsionChernClass_of_isRationalHomologySphere o' hY' t'
    have e₁ :=
      hdeg.cobordisms.1 D D' t t' e h c n x y θ p ψ r F htt htt' hx hy hg he hc hp hT hθ hF hr
    have e₂ :=
      hdeg'.cobordisms.1 D D' t t' e h c n x y θ p ψ r F htt htt' hx hy hg he hc hp hT hθ hF hr
    linarith

end FurtherProofs.DInvariant.FloerTheory.GradingDefect

end
