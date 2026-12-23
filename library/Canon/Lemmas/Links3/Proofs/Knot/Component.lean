import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# A component of a link as a knot

`Canon.Link.componentKnot` is the `i`-th component of a link of curves of period one, as a knot;
`Knot.Link.component` is that of a link of curves of period `2π`.  The change of parameter `t ↦ 2πt`
carries the one to the other.
-/

open scoped Manifold

namespace Published3.Links

/-- **Components.**  Changing the parameter of a link of `ℝ³` from period `2π` to period one and
taking the `i`-th component, as a knot, can be done in either order.  By
`Published3.Links.LinkBasic.link_agreement` every link of period one arises by this change of
parameter. -/
theorem componentKnot_toPeriodOne {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : L.toPeriodOne.componentKnot i = (L.component i).toPeriodOneKnot :=
  rfl

end Published3.Links
