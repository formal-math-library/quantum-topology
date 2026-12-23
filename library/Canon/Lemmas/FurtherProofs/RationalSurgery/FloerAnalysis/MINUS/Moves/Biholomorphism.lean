/-
Biholomorphic doubly pointed diagrams have equivalent minus complexes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.RelativeGradings

/-!
# The minus complex under biholomorphisms

A biholomorphism that carries circles and points carries a good path of one diagram to a good path
of the other with an equivalent complex.  With the equivalence of the good paths of each diagram
this gives the equivalence for all good paths of the two.

## Main results

* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_of_biholomorphism`: biholomorphic diagrams.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **Biholomorphisms keep the minus complex.**  If on valid diagrams the minus complexes of all
good paths are equivalent up to shifts, then so are those of two diagrams that a biholomorphism
carries into each other. -/
theorem areEquivalentForGoodPaths_of_biholomorphism
    (hrefl : ∀ R : DoublyPointed, R.IsValid →
      R.AreEquivalentForGoodPaths DoublyPointed.IsGood R)
    (P Q : DoublyPointed) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface)
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : range (fun i => range (e ∘ P.D.upper i)) = range (range ∘ Q.D.upper))
    (hw : e (P.D.w P.m) = Q.D.w Q.m) (hz : e P.z = Q.z) (hP : P.IsValid) (hQ : Q.IsValid) :
    P.AreEquivalentForGoodPaths DoublyPointed.IsGood Q := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro A A' J J' hJ hJ'
  obtain ⟨B, -, hB⟩ := DoublyPointed.exists_transport 3 hl hu hw hz A
  obtain ⟨K, hK, hKr, -, -, -, hequiv⟩ := hB J hJ.1 hJ.2
  exact (hequiv (hrefl P hP A A J J hJ hJ)).trans (hrefl Q hQ B A' K J' ⟨hK, hKr⟩ hJ')
    hQ.exists_isRelativeGrading

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves
