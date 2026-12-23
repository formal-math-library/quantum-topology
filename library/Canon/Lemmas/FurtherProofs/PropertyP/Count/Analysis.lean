/-
The analysis on twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Space
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.TorusEnds

/-!
# The analysis on twisted spaces

The hypotheses which the theorems on the equation of anti-self-duality make on a framed
four-manifold hold for twisted spaces.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_structureFunction_le`: bounds for the frame.
* `FurtherProofs.PropertyP.TwistedSpace.exists_isEmbedded`: the embedding of `L²_1` in `L⁴`.
* `FurtherProofs.PropertyP.TwistedSpace.denseRange_smoothJet`: smooth forms are dense.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedSpace

variable (X : TwistedSpace)

theorem isExhaustion : IsExhaustion X.frame X.time := X.isEndSystem.isExhaustion X.isLocalFrameOn

/-- The structure functions of the frame are bounded. -/
theorem exists_structureFunction_le :
    ∃ N, ∀ x i j k, |structureFunction X.isLocalFrameOn i j k x| ≤ N :=
  (X.isEndSystem.hasTranslations X.isLocalFrameOn).exists_structureFunction_le X.isLocalFrameOn
    (X.isEndSystem.isCompact_le 1)

/-- Twisted forms of class `L²_1` lie in `L⁴`. -/
theorem exists_isEmbedded : ∃ C : ℝ≥0, IsEmbedded X.isLocalFrameOn pairTwist C := by
  obtain ⟨C, hC⟩ := X.isEndSystem.exists_isSobolevPiece_univ X.isLocalFrameOn
  exact ⟨_, X.isExhaustion.isEmbedded X.isLocalFrameOn hC pairTwist⟩

/-- Smooth twisted forms are dense in those of class `L²_1`. -/
theorem denseRange_smoothJet :
    DenseRange (smoothJet (twistForm pairTwist) imaginaryForms X.isLocalFrameOn) :=
  PropertyP.denseRange_smoothJet X.isTwist
    X.isTwist.isIsometricAction_twistForm.isTwistedProjection X.isExhaustion

end FurtherProofs.PropertyP.TwistedSpace
