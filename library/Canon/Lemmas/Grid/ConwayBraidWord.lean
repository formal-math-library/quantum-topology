/-
The Conway polynomial of a link presented by a grid diagram, from the braid word of the diagram.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Burau.ConwaySkein
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.JumpMatrix
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.ConwayDescent

/-!
# The Conway polynomial of a link with a grid presentation

A link of the 3-sphere presented by a planar grid diagram `G` with at least one column is the
closure of the braid of the braid word of `G` (`Grid.Diagram.exists_isClosedBraid_isotopic`),
which has at least one strand (`Grid.Diagram.braidStrands_pos`).
Hence the closure diagram of that word is a diagram of the link, and the Conway polynomial of
every diagram of the link is the Conway polynomial that the Burau representation gives for the
braid.

## Main results

* `Grid.Diagram.isDiagramOfSphere_closureDiagram_braidWord`: the closure diagram of the braid
  word of `G` is a diagram of every link presented by `G`.
* `Grid.Diagram.presents_iff_isDiagramOfSphere_closureDiagram`: it is a diagram of no other link.
* `Grid.Diagram.conway_eq_conwayPolynomial_braidWord`: the Conway polynomial of a diagram of a
  link presented by `G` is `Burau.conwayPolynomial` of the braid of `G.braidWord`.
-/

open scoped Manifold

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The closure diagram of the braid word of a grid diagram is a diagram of every link that the
grid diagram presents. -/
theorem isDiagramOfSphere_closureDiagram_braidWord (G : Diagram n) {l : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.Presents L) :
    (Braid.closureDiagram G.braidWord).IsDiagramOfSphere
      (Braid.closureOrientation G.braidWord) L := by
  obtain ⟨start, L₃, hL₃, hiso⟩ := hG
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L₃ start hL₃
  exact ⟨C, hiso.symm.trans (Knot.Link.isotopic_toSphere_iff.2 hLC), hC.isDiagramOf⟩

/-- **The links with a grid presentation given by `G`** are exactly the oriented links that have
the closure diagram of the braid word of `G` as a planar diagram. -/
theorem presents_iff_isDiagramOfSphere_closureDiagram (G : Diagram n) {l : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.Presents L ↔ (Braid.closureDiagram G.braidWord).IsDiagramOfSphere
      (Braid.closureOrientation G.braidWord) L := by
  refine ⟨G.isDiagramOfSphere_closureDiagram_braidWord, fun h => ?_⟩
  obtain ⟨K, hK⟩ := G.exists_link_presents
  have hd := G.isDiagramOfSphere_closureDiagram_braidWord hK
  obtain rfl := hd.numComponents_eq.symm.trans h.numComponents_eq
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨C', hC', h'⟩ := hd
  exact hK.of_equivalent (hC'.equivalent.trans
    ((Knot.Link.equivalent_toSphere_iff.2 (h'.equivalent h)).trans hC.symm.equivalent))

/-- **The Conway polynomial of a link with a grid presentation.**  The Conway polynomial of every
diagram of a link presented by a grid diagram `G` whose braid has at least one strand is the
Conway polynomial of the braid of the braid word of `G`, the one that the Burau representation
gives. -/
theorem conway_eq_conwayPolynomial_braidWord (G : Diagram n) [NeZero G.braidStrands] {l : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hG : G.Presents L)
    (D : _root_.Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOfSphere o L) :
    LinkPoly.conway D o =
      Burau.conwayPolynomial (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)) := by
  have h1 : LinkPoly.conway D o = LinkPoly.conway (Braid.closureDiagram G.braidWord)
      (Braid.closureOrientation G.braidWord) :=
    Homfly.eq_of_isDiagramOfSphere LinkPoly.isHomflyPT_conway (D := ⟨D, o⟩)
      (D' := ⟨Braid.closureDiagram G.braidWord, Braid.closureOrientation G.braidWord⟩) hD
      (G.isDiagramOfSphere_closureDiagram_braidWord hG) (Knot.Link.Equivalent.refl L)
  have key : ∀ (N : ℕ) [NeZero N] (w : List (Fin (N - 1) × Bool)),
      LinkPoly.conway (Braid.closureDiagram w) (Braid.closureOrientation w) =
        Burau.conwayPolynomial (Braid.BraidGroup.mk N (FreeGroup.mk w)) := by
    intro N _ w
    have hN : N ≠ 0 := NeZero.ne N
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    exact LinkPoly.isHomflyPT_conway.apply_closureDiagram_eq_conwayPolynomial w
  rw [h1]
  exact key _ _

end Diagram

end Grid
