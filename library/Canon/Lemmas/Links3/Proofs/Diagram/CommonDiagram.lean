import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Montesinos.WordLinks
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link

/-!
# Links with a common diagram

A diagram without directions determines the link up to isotopy and reversal of components, and
links that differ so have the same diagrams.

## Main results

* `Published3.Links.CommonDiagram.isIsotopicUnoriented`,
  `Published3.Links.CommonDiagram.unorientedEquivalent`: two links with one diagram.
* `Published3.Links.CommonDiagram.exists_isDiagramOfSphere`: the diagrams of equivalent links.
* `Published3.Links.CommonDiagram.exists_link`: every official code is a diagram of a link.
-/

open scoped Manifold

namespace Published3.Links.CommonDiagram

/-- Two links with the same diagram, without directions, are isotopic as unoriented links. -/
theorem isIsotopicUnoriented {D : Canon.UnorientedDiagram} {L L' : Canon.Link}
    (h : D.Represents L) (h' : D.Represents L') : L.IsIsotopicUnoriented L' := by
  obtain ⟨E, hE, r, hr⟩ := h
  obtain ⟨E', hE', r', hr'⟩ := h'
  obtain ⟨M, hM, hLM⟩ := Canon.UnorientedWord.exists_represents_of_isIso hr (hE.trans hE'.symm)
  have key : ∀ (N : Canon.Link) (s : Fin N.numComponents → Bool),
      N.IsIsotopicUnoriented (N.reverseComponents s) :=
    fun N s => ⟨s, Canon.Link.isIsotopic_refl _⟩
  exact ((key L r).trans hLM).trans ((hM.isIsotopic hr').isIsotopicUnoriented.trans
    (key L' r').symm)

variable {n : ℕ} {P : Diagram.PD}
  {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Two links of the 3-sphere with one official diagram, with some directions, are equivalent as
unoriented links. -/
theorem unorientedEquivalent (h : ∃ o, P.IsDiagramOfSphere o K)
    (h' : ∃ o, P.IsDiagramOfSphere o K') : K.UnorientedEquivalent K' := by
  obtain ⟨o, L, hL, hd⟩ := h
  obtain ⟨o', L', hL', hd'⟩ := h'
  have hu : L.UnorientedEquivalent L' := Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.1
    (isIsotopicUnoriented (Diagram.PD.exists_isDiagramOf_iff_represents.1 ⟨o, hd⟩)
      (Diagram.PD.exists_isDiagramOf_iff_represents.1 ⟨o', hd'⟩))
  exact hL.equivalent.unorientedEquivalent.trans
    ((Knot.Link.unorientedEquivalent_toSphere_iff.2 hu).trans
      hL'.equivalent.unorientedEquivalent.symm)

/-- A diagram of a link of the 3-sphere is, with some directions, a diagram of every link equivalent
to it as an unoriented link. -/
theorem exists_isDiagramOfSphere (h : ∃ o, P.IsDiagramOfSphere o K)
    (hK : K.UnorientedEquivalent K') : ∃ o, P.IsDiagramOfSphere o K' := by
  obtain ⟨o, L, hL, hd⟩ := h
  obtain ⟨L', hL'⟩ := K'.exists_isotopic_toSphere
  have hu : L.UnorientedEquivalent L' := Knot.Link.unorientedEquivalent_toSphere_iff.1
    (hL.equivalent.unorientedEquivalent.symm.trans
      (hK.trans hL'.equivalent.unorientedEquivalent))
  obtain ⟨o', h'⟩ := Diagram.PD.exists_isDiagramOf_iff_represents.2
    ((Diagram.PD.exists_isDiagramOf_iff_represents.1 ⟨o, hd⟩).of_isIsotopicUnoriented
      (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2 hu))
  exact ⟨o', L', hL', h'⟩

/-- Every official code is, with some directions, a diagram of a link of the 3-sphere. -/
theorem exists_link (P : Diagram.PD) :
    ∃ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (o : P.Orientation), P.IsDiagramOfSphere o K := by
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨M, hM⟩ := Canon.LinkDiagram.IsPlanar.exists_represents (P.toLinkDiagram_isPlanar o)
  rw [← Knot.Link.toPeriodOne_ofPeriodOne M] at hM
  exact ⟨_, _, o, _, .refl _, Diagram.PD.isDiagramOf_iff_represents.2 hM⟩

end Published3.Links.CommonDiagram
