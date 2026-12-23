import Canon.Aarhus.Proofs.RationalSurgery.HopfValue
import Canon.Published2.JacobiDiagram.CircleChord

/-!
# The circle with one chord

The proof of the rational surgery formula names the class of the circle with one chord,
`Aarhus.closedTheta`.  It is the official class over the complex numbers.
-/

namespace Published2.Links.Jacobi

/-- The circle with one chord of the proof of the rational surgery formula is the official one, over
the complex numbers. -/
theorem closedTheta_eq : _root_.Aarhus.closedTheta = JacobiDiagram.circleChord ℂ :=
  rfl

end Published2.Links.Jacobi
