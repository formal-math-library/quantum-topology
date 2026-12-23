import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ColouredJonesSeries
import Canon.Published3.KnotPolynomial.JonesDegree

/-!
# The degrees of the coloured Jones polynomials of a knot

For a planar code `D : Canon.LinkDiagram` with one component, and the code `Diagram.PD.ofUnoriented`
with labelled darts read from it, the highest and the lowest powers of `q` in the coloured Jones
polynomials with the value one on the unknot agree.  The official degrees count the colours by the
highest weight, those of the code by the dimension, so that the colour `n` of the one is the colour
`n + 1` of the other.

## Main results

* `Published3.Links.minJonesDegree_eq`, `Published3.Links.maxJonesDegree_eq`
-/

open Diagram.PD

namespace Published3.Links

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- **The lowest degrees agree**: the official minimum degree of a knot diagram in the colour `n` is
that of the code in the colour `n + 1`. -/
theorem minJonesDegree_eq (hD : D.numComponents = 1) (n : ℕ) :
    minJonesDegree (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) n =
      D.reducedColoredJonesMinDegree (n + 1) := by
  have key := (LinkPoly.cableBracketsAgree_toLinkDiagram (ofUnoriented D.toUnorientedDiagram h)
    (ofLinkOrientation D h)).minQDegree_coloredJonesRatio_eq (writhe_toLinkDiagram _ _).symm
    ((ColouredJonesSeries.card_component D h).trans hD) (n + 1)
  rwa [toLinkDiagram_ofUnoriented] at key

/-- **The highest degrees agree**: the official maximum degree of a knot diagram in the colour `n`
is that of the code in the colour `n + 1`. -/
theorem maxJonesDegree_eq (hD : D.numComponents = 1) (n : ℕ) :
    maxJonesDegree (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) n =
      D.reducedColoredJonesMaxDegree (n + 1) := by
  have key := (LinkPoly.cableBracketsAgree_toLinkDiagram (ofUnoriented D.toUnorientedDiagram h)
    (ofLinkOrientation D h)).maxQDegree_coloredJonesRatio_eq (writhe_toLinkDiagram _ _).symm
    ((ColouredJonesSeries.card_component D h).trans hD) (n + 1)
  rwa [toLinkDiagram_ofUnoriented] at key

end Published3.Links
