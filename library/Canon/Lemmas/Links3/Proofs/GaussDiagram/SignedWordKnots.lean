import Canon.Lemmas.Checks.Proofs.RealizableChains
import Canon.Lemmas.Links3.GaussDiagram.CutOpen
import Canon.Lemmas.Links3.Proofs.Diagram.DiagramsOfLinks
import Canon.Lemmas.Links3.Proofs.GaussDiagram.RealizableWord
import Canon.Lemmas.Links3.Proofs.Virtual.ReidemeisterCodes
import Canon.Published3.GaussDiagram.SignedGaussCode
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Code

/-!
# Signed Gauss words of knots

The tabulation of the small knots describes a knot of the 3-sphere by a signed Gauss word and
compares the words by Reidemeister moves. For a valid word, these are the official signed Gauss
codes of the knot and the chains of Reidemeister moves through realizable Gauss diagrams.

## Main results

* `Published3.Links.SignedWord.isCodeOf_iff`: the words of a knot.
* `Published3.Links.SignedWord.equivalent_iff_realizableEquiv`: the equivalence of words.
-/

open VolumeConjecture.Expansion
open scoped Manifold

namespace Published3.Links.SignedWord

variable {W W' : VolumeConjecture.Expansion.SignedWord}

/-- The code of a valid word has the diagram of the word on the circle. -/
theorem isIso_gaussDiagram_diagram (h : W.Valid) :
    (circular h).toSuccessor.IsIso W.diagram.gaussDiagram := by
  rw [toSuccessor_circular, VolumeConjecture.Expansion.SignedWord.diagram,
    Canon.GaussDiagram.gaussDiagram_toLinkDiagram_eq]
  exact Canon.GaussDiagram.isIso_refl _

/-- **The words of a knot.** A valid word is the word of a diagram of a knot exactly when its based
Gauss diagram is a signed Gauss code of the knot. -/
theorem isCodeOf_iff (h : W.Valid)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    W.IsCodeOf K ↔ IsSignedGaussCode (based h) K := by
  constructor
  · rintro ⟨-, L, hL, hK⟩
    obtain ⟨hp, P, hP, L', hL', hPL⟩ := (DiagramsOfLinks.represents_iff L _).1 hL
    have hD := hP.isProjectionOf_toLinkDiagram hPL
    rw [toLinkDiagram_ofUnoriented] at hD
    obtain ⟨G, hG, hi⟩ := (GaussDiagrams.isIso_gaussDiagram_iff hPL hD (circular h)).1
      (isIso_gaussDiagram_diagram h)
    exact ⟨P, circular h, ⟨L, ⟨L', hL', hPL⟩, Knot.Link.unorientedEquivalent_iff.2 hK⟩,
      hasGaussDiagram_of_iso hG hi, isCutOf_based h⟩
  · rintro ⟨P, G, ⟨L, ⟨L', hL', hP⟩, hK⟩, hG, hcut⟩
    have hD := GaussDiagramB.isProjectionOf_toSuccessor
      (hasGaussDiagram_of_isCutOf hG hcut (isCutOf_based h)) hP
    rw [toSuccessor_circular] at hD
    exact ⟨h, L, ⟨L'.toPeriodOne, Knot.Link.isIsotopic_toPeriodOne hL', hD⟩,
      Knot.Link.unorientedEquivalent_iff.1 hK⟩

/-- **The equivalence of words.** Two valid words are equivalent exactly when their Gauss diagrams
on the circle are joined by Reidemeister moves through realizable Gauss diagrams. -/
theorem equivalent_iff_realizableEquiv (h : W.Valid) (h' : W'.Valid) :
    W.Equivalent W' ↔ (circular h).RealizableEquiv (circular h') := by
  have hr {V : VolumeConjecture.Expansion.SignedWord} (hV : V.Valid) :
      (circular hV).IsRealizable ↔ V.diagram.IsPlanar := by
    rw [GaussDiagrams.isRealizable_iff_isPlanar, toSuccessor_circular]
    rfl
  have key (hp : W.diagram.IsPlanar) (hp' : W'.diagram.IsPlanar) :
      W.diagram.ReidemeisterEquiv W'.diagram ↔ (circular h).RealizableEquiv (circular h') := by
    rw [Checks.RealizableChains.realizableEquiv_iff_virtualEquiv ((hr h).2 hp) ((hr h').2 hp')]
    exact ReidemeisterCodes.reidemeisterEquiv_iff_virtualEquiv hp hp'
      (isIso_gaussDiagram_diagram h) (isIso_gaussDiagram_diagram h')
  exact ⟨fun ⟨hp, hp', hR⟩ => (key hp hp').1 hR, fun hR =>
    have hp := (hr h).1 hR.1
    have hp' := (hr h').1 hR.2.1
    ⟨hp, hp', (key hp hp').2 hR⟩⟩

end Published3.Links.SignedWord
