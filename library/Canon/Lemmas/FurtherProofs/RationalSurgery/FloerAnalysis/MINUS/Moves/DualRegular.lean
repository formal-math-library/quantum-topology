/-
Good paths stay good when the two families are interchanged and the path is reversed.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.TurnedChart
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid

/-!
# Good paths of the interchanged diagram

The half turn carries the non-constant discs between generators for a path to those of the
interchanged diagram for the reversed path, and keeps their regularity.  So reversed good paths
are good, and an equivalence for good paths of the interchanged diagrams gives one of the
diagrams.

## Main results

* `FloerAnalysis.PointedDiagram.IsMinusRegular.dual`: regularity for the minus complex is kept.
* `FloerAnalysis.DoublyPointed.IsGood.dual`: good paths are kept.
* `FloerAnalysis.DoublyPointed.AreEquivalentForGoodPaths.of_dual`: equivalences transfer.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The reversed path is regular for the minus complex of the interchanged diagram. -/
theorem PointedDiagram.IsMinusRegular.dual {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : D.IsMinusRegular p J) :
    (Duality.dual D).IsMinusRegular p (Duality.reversePath 𝓘(ℝ, Fin D.d → ℂ) J) := by
  intro x y φ u hu hne
  have hv := Duality.halfTurn_mem_moduliSpace 𝓘(ℝ, Fin D.d → ℂ) hu
  erw [Duality.reversePath_reversePath] at hv
  obtain ⟨-, hw, -, -⟩ := hu
  obtain ⟨z, hz⟩ := hne
  have hne' : ∃ z, Duality.halfTurn u z ≠ (y : SymmetricProductSpace D.Surface D.d) := by
    by_contra hc
    push Not at hc
    have hall : ∀ z, u z = (y : SymmetricProductSpace D.Surface D.d) := fun z => by
      have h1 := hc (Duality.negDisk z)
      rwa [show Duality.halfTurn u (Duality.negDisk z) = u z from
        congrArg u (Subtype.ext (neg_neg (z : ℂ)))] at h1
    exact hz (((hall z).trans (hall ⟨-Complex.I, by simp⟩).symm).trans (hw.1 _ rfl))
  have hreg := StripTurn.isRegularDisc_halfTurn
    (h (Duality.dualGenerator D y) (Duality.dualGenerator D x) _ (Duality.halfTurn u) hv hne')
  rwa [Duality.halfTurn_halfTurn] at hreg

namespace DoublyPointed

open _root_.FloerAnalysis.DoublyPointed

/-- The reversed path of a good path is good for the interchanged diagram. -/
theorem IsGood.dual {P : DoublyPointed} {A : AnalyticData P.D} {J : P.Path}
    (h : P.IsGood A J) :
    P.dual.IsGood (Duality.dualData A) (Duality.reversePath 𝓘(ℝ, Fin P.D.d → ℂ) J) :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ⟨Duality.isPath_reversePath h.1, PointedDiagram.IsMinusRegular.dual h.2⟩

/-- **Interchanging the families**: if the interchanged diagrams have equivalent minus complexes
for good paths, so have the diagrams. -/
theorem AreEquivalentForGoodPaths.of_dual {P Q : DoublyPointed}
    (h : P.dual.AreEquivalentForGoodPaths IsGood Q.dual) :
    P.AreEquivalentForGoodPaths IsGood Q :=
  fun A A' _ _ hJ hJ' => AreRelativelyEquivalent.of_dual
    (h (Duality.dualData A) (Duality.dualData A') _ _ hJ.dual hJ'.dual)

end DoublyPointed

end FurtherProofs.RationalSurgery.FloerAnalysis
