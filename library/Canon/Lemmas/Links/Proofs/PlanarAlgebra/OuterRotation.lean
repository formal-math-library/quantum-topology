import Canon.Lemmas.PlanarAlgebra.Annular.Structure.ShadedFactor
import Canon.PlanarAlgebra.AnnularTL.Witnesses.BaseForm

/-!
# Turning the outer circle of an annular diagram

`AnnularTL.Diagram.shiftOuter` turns the outer boundary circle of an annular Temperley–Lieb diagram
by `r` marked points. This is the composite of the diagram with the radial diagram
`AnnularTL.Diagram.rotation` that is turned by `r` points in the other direction, and no circle is
erased on composing.

## Main results

* `Published.Links.OuterRotation.shiftOuter_eq`: turning the outer circle is composition with a
  rotation.
* `Published.Links.OuterRotation.rotation_eq`: the rotations are the turned identity diagrams.
-/

namespace Published.Links.OuterRotation

open AnnularTL

variable {n p : ℕ}

/-- **Turning the outer circle is composition with a rotation**: for a diagram `D` from `n` inner
points to `p` outer points, `AnnularTL.Diagram.shiftOuter r D` is the composite of `D` with
`AnnularTL.Diagram.rotation p (-r)`, and the composition erases no circle. -/
theorem shiftOuter_eq (r : ℤ) (D : Diagram n p) :
    D.shiftOuter r = (Diagram.rotation p (-r)).comp D ∧
      (Diagram.rotation p (-r)).circles D = 0 := by
  have h := Diagram.comp_rotation D.adjoint r
  have e : (Diagram.rotation p r).adjoint = Diagram.rotation p (-r) :=
    Witnesses.adjoint_rotation p r
  constructor
  · rw [Diagram.shiftOuter, ← h.1, Diagram.adjoint_comp, Diagram.adjoint_adjoint, e]
  · rw [← e, ← h.2, ← Diagram.circles_adjoint, Diagram.adjoint_adjoint]

/-- The diagram `AnnularTL.Diagram.rotation n c` is the identity diagram with its outer circle
turned by `c` points in the other direction. -/
theorem rotation_eq (n : ℕ) (c : ℤ) :
    Diagram.rotation n c = (Diagram.id n).shiftOuter (-c) := by
  rw [(shiftOuter_eq (-c) (Diagram.id n)).1, neg_neg, Diagram.comp_id]

end Published.Links.OuterRotation
