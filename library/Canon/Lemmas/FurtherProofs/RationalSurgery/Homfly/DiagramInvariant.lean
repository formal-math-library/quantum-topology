/-
From a HOMFLY-PT function on oriented diagrams to a function on oriented links.
-/
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.KinkedUnlink
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.KauffmanChain

/-!
# From diagrams to links

A function on oriented diagrams that satisfies the HOMFLY-PT relations (`LinkPoly.IsHomflyPT`) is
invariant under the Reidemeister moves.  By Reidemeister's theorem its value on a diagram of a
link of the 3-sphere depends on the link only.  This file studies the resulting function on links:
it is an invariant, it is `1` on the unknot, and it satisfies the skein relation on the triples of
links which have diagrams that form a skein triple of diagrams (`Diagram.IsLinkSkeinTriple`).

## Main results

* `Diagram.PD.IsDiagramOfSphere.planarChain`: Reidemeister's theorem for oriented links of the
  3-sphere: two diagrams of equivalent oriented links are joined by relabellings and oriented
  Reidemeister moves through planar codes.
-/

open scoped Manifold

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PD

open _root_.Diagram.PD

/-- **Reidemeister's theorem for oriented links of the 3-sphere.**  Two oriented codes that are
diagrams of equivalent oriented links of the 3-sphere are related by a finite sequence of
relabellings and oriented Reidemeister moves, all codes of the sequence being planar. -/
theorem IsDiagramOfSphere.planarChain {k : ℕ} {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (h' : P'.IsDiagramOfSphere o' K') (hK : K.Equivalent K') :
    PlanarChain ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨L, hL, hPL⟩ := h.of_equivalent hK
  exact hPL.planarChain (h'.isDiagramOf hL)

end PD

end FurtherProofs.RationalSurgery.Diagram

namespace FurtherProofs.RationalSurgery.Homfly

open FurtherProofs.RationalSurgery

variable {R : Type*} [CommRing R]

/-- A function on oriented diagrams that satisfies the HOMFLY-PT relations takes the same value
on any two diagrams of equivalent oriented links of the 3-sphere. -/
theorem eq_of_isDiagramOfSphere {a : Rˣ} {z : R}
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F) {k : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {D D' : Σ D : Diagram.PD, D.Orientation} (h : D.1.IsDiagramOfSphere D.2 K)
    (h' : D'.1.IsDiagramOfSphere D'.2 K') (hK : K.Equivalent K') : F D = F D' :=
  hF.eq_of_planarChain (h.planarChain h' hK)

end FurtherProofs.RationalSurgery.Homfly
