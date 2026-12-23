import Canon.Lemmas.ColoredJones.Tail.VertexGround
import Canon.Published3.Diagram.VertexState

/-!
# Spin states of a diagram code

The proof that the coefficients of the coloured Jones polynomials are stable uses spin states of a
diagram code. They are the states of the vertex model of the Jones polynomial.
-/

namespace Published3.Links

/-- The spin states of a diagram are the states of its vertex model. -/
theorem isSpinState_iff_isVertexState (D : Diagram.PD) (x : D.Dart → Bool) :
    D.IsSpinState x ↔ IsVertexState D x := by
  refine and_congr_right fun _ => forall_congr' fun c => ?_
  rw [Diagram.VertexLocal.Balanced, Finset.sum_boole]
  exact_mod_cast Iff.rfl

end Published3.Links
