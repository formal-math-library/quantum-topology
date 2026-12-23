/-
What the bound uses of the correction term over the field with two elements by itself.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.Proofs.TowerBottoms
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Assembly
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Negation
import Canon.Lemmas.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.HeegaardFloer.Proofs.SphereValue

/-!
# The correction term over the field with two elements as the bound uses it

Given an absolute grading, every structure of a rational homology sphere has exactly one
correction term over the field with two elements and that of the three-sphere is zero; given
moreover the towers of `HF^∞`, a cobordism raises these numbers when it does so upside down.

## Main results

* `FloerTheory.NegativeDefinite.existsUnique_modTwoCorrectionTerms`: exactly one number.
* `FloerTheory.NegativeDefinite.modTwoCorrectionTerms_sphere`: zero on the sphere.
* `FloerTheory.NegativeDefinite.raises_modTwo_of_upsideDown`: upside down.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- Two absolute gradings agreeing, there is exactly one number, given one grading. -/
theorem existsUnique_modTwoCorrectionTerms (hdef : ∃ deg, IsAbsoluteGrading deg)
    (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃! d, modTwoCorrectionTerms M t d := by
  obtain ⟨deg, hdeg⟩ := hdef
  exact CorrectionTerm.existsUnique_modTwo hM hdeg t fun _ _ h h' D hg =>
    GradingAgreement.agree_of_isAbsoluteGrading M.orientation hM t h h' D hg

/-- The number of the three-sphere is zero. -/
theorem modTwoCorrectionTerms_sphere (hdef : ∃ deg, IsAbsoluteGrading deg)
    (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (h : Nonempty (M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    modTwoCorrectionTerms M t 0 := by
  obtain ⟨deg, hdeg⟩ := hdef
  obtain ⟨Φ⟩ := h
  have hM := isRationalHomologySphere_of_homeomorph_sphere Φ.toHomeomorph
  obtain ⟨D, hg, hd⟩ := exists_bottom_zero_of_diffeomorph_sphere hdeg M.orientation Φ t
  exact CorrectionTerm.isCorrectionTermModTwo_of_bottom hM (fun _ _ h h' D hg =>
    GradingAgreement.agree_of_isAbsoluteGrading M.orientation hM t h h' D hg) hdeg hg hd

/-- A cobordism raises the numbers when it does so upside down. -/
theorem raises_modTwo_of_upsideDown (hinf : MirrorDegree.HaveInfinityTowers)
    {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (h : Raises modTwoCorrectionTerms W.upsideDown) : Raises modTwoCorrectionTerms W :=
  Raises.of_upsideDown hM hN
    (fun _ _ _ hY hd => MirrorDegree.isCorrectionTermModTwo_neg hinf hY hd) h

end FloerTheory.NegativeDefinite

end
