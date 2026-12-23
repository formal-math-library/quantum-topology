import Canon.Other.Proofs.Lemmas.Skein.Torus.VacuumRepresentation
import Canon.Published2.KauffmanBracket.UnknotValue
import Canon.QHolonomic.TorusAction

/-!
# The vacuum representation and the action of the quantum torus on sequences

The Weyl elements of `Canon.Skein.Torus.Vacuum` act on two-sided sequences as the generators of the
quantum torus do by `QHolonomic.torusAction`, up to a sign and a quarter turn of the exponents, and
the value of a trivial circle is the same number in both places.
-/

namespace Published2.Links.Skein

open _root_.Skein

variable {R : Type*} [CommRing R]

/-- The value of a trivial circle is `-A ^ 2 - A ^ (-2)`. -/
theorem circleValue_eq_unknotValue (A : Rˣ) :
    Canon.Skein.Torus.Vacuum.circleValue A = KauffmanBracket.unknotValue A := by
  rw [Canon.Skein.Torus.Vacuum.circleValue, KauffmanBracket.unknotValue]
  ring

/-- The Weyl element of exponents `(p, q)` acts on sequences as the generator of exponents
`(q, -p)` of the quantum torus does, times the sign `(-1) ^ (p + q)`. -/
theorem weyl_eq_torusAction (A : Rˣ) (v : ℤ × ℤ) :
    Canon.Skein.Torus.Vacuum.weyl A v =
      (((-1) ^ (v.1 + v.2) : Rˣ) : R) •
        QHolonomic.torusAction A (QuantumTorus.e A detForm (v.2, -v.1)) := by
  refine LinearMap.ext fun f => funext fun n => ?_
  have h : QHolonomic.torusAction A (QuantumTorus.e A detForm (v.2, -v.1)) =
      QHolonomic.shiftScale A (v.2, -v.1) := QuantumTorus.lift_e _ _ _ _
  rw [h, Canon.Skein.Torus.Vacuum.weyl_apply, Canon.Skein.Torus.Vacuum.factor, Units.val_mul,
    mul_assoc]
  change _ = _ * (((A ^ (2 * -v.1 * n + v.2 * -v.1) : Rˣ) : R) * f (n + v.2))
  congr 5
  ring

end Published2.Links.Skein
