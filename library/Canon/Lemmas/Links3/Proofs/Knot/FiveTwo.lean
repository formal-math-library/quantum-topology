import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Knot.SmallTwistKnots
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The knot `5₂` in the sphere and in space

A knot of the 3-sphere is the knot `5₂` of the knot table when a double twist diagram of five
crossings is a diagram of it; for a knot of space with period one the condition is that the same
code represents it.  Every knot of the sphere is isotopic to the image of a knot of space, and for
such images the two notions agree.
-/

open scoped Manifold

namespace Published3.Links.FiveTwo

/-- The image of a link in the sphere has the double twist diagram `J(k, l)` exactly when the link,
run with period one, has it. -/
private theorem isDoubleTwist_toSphere_iff {k l : ℤ} {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Knot.IsDoubleTwist k l L.toSphere ↔ L.toPeriodOne.IsDoubleTwist k l := by
  have hcode := Knot.isIso_doubleTwistDiagram_toUnoriented k l
  have hrep : (Knot.doubleTwistDiagram k l).toUnoriented.Represents L.toPeriodOne ↔
      (Canon.doubleTwistDiagram k l).Represents L.toPeriodOne :=
    ⟨fun ⟨E, hE, h⟩ => ⟨E, hE.trans hcode, h⟩, fun ⟨E, hE, h⟩ => ⟨E, hE.trans hcode.symm, h⟩⟩
  refine Iff.trans ?_ (Diagram.PD.exists_isDiagramOf_iff_represents.trans hrep)
  refine exists_congr fun o => ⟨?_, fun h => ⟨L, .refl _, h⟩⟩
  rintro ⟨L', hL, hd⟩
  exact hd.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere hL).symm

/-- **The knot `5₂`.** The image in the 3-sphere of a knot of space is the knot `5₂` of the knot
table exactly when the knot, run with period one, is the knot `5₂`. -/
theorem isFiveTwo_toSphere_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    Knot.IsFiveTwo K.toSphere ↔ K.toPeriodOneKnot.IsFiveTwo :=
  or_congr (isDoubleTwist_toSphere_iff K) (isDoubleTwist_toSphere_iff K)

end Published3.Links.FiveTwo
