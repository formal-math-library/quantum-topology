import Canon.Lemmas.Khovanov.ArcAlgebra.LinkTangleComplex

/-!
# The tangle complex of a link diagram

The proofs write `KhovanovArc.linkBimoduleComplex D o` for the official complex of a tangle diagram,
taken for the link diagram `D` as a tangle diagram without end points.
-/

namespace Published3.Links

open KhovanovArc

/-- The complex of bimodules of a link diagram is the official complex of the tangle diagram without
end points that it is. -/
theorem linkBimoduleComplex_eq_tangleComplex (D : Diagram.PD) (o : D.Orientation) :
    linkBimoduleComplex D o = tangleComplex (linkTangle D) (linkTangleOrientation o) :=
  rfl

end Published3.Links
