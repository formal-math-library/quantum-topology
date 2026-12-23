/-
The good paths of a doubly pointed diagram are the paths of its data with transverse strips.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.ValidDiagram

/-!
# Good paths of almost complex structures

For the minus complex of a doubly pointed diagram the proofs ask of a path of almost complex
structures that the linearised equation is onto, between Sobolev spaces, at every holomorphic disc
between two generators that is not constant.  The notion of the library asks it at every disc,
between exponentially decaying sections.  For the paths of given analytic data the two agree:
solutions of the linearised equation are regular, and at a constant disc the equation is always
onto, since the two tori cross transversally.

## Main results

* `Published3.Links.GoodPath.isGood_iff`: a path is good exactly when it is a path of the data
  whose moduli spaces are transversally cut out.
-/

open scoped ENNReal
open FloerAnalysis HeegaardFloer Set

namespace Published3.Links.GoodPath

open FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed (IsGood)

/-- A path `J` is good for the analytic data of a doubly pointed diagram exactly when it is a path
of the data and, as a family over the strip that does not depend on the time, has transversally cut
out moduli spaces between the two tori. -/
theorem isGood_iff (P : DoublyPointed) (A : AnalyticData P.D) (J : P.Path) :
    IsGood P A J ↔ A.IsPath J ∧ IsTransverseStripFamily (fun s _ => J s)
      (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine and_congr_right fun hJ => Iff.trans ⟨fun h => ?_, fun h => ?_⟩
    GenericPaths.isTransverseStripFamily_const_iff.symm
  · refine FloerTheory.GenusOneExample.isTransverse_of_smoothDiscs (TR.hasSmoothDiscs A) hp
      ENNReal.ofNat_ne_top ⟨J, hJ⟩ fun x y u hu hne => ?_
    refine h x y _ u ⟨hJ.1, hu.1, rfl, hu.2⟩ ?_
    by_contra! hc
    obtain ⟨z, z', hz⟩ := hne
    exact hz ((hc z).trans (hc z').symm)
  · exact FloerTheory.GenericPaths.isMinusRegular_of_isTransverse A hp ENNReal.ofNat_ne_top hJ h

end Published3.Links.GoodPath
