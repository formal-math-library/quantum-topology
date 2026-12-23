/-
The lift of the extended Rogers dilogarithm to complex numbers.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.RogersValue

/-!
# The extended Rogers dilogarithm

* `Published3.Links.ExtendedRogers.extendedRogers_eq`: the extended Rogers dilogarithm of a
  flattening is the class of its lift to a complex number.
-/

open scoped Real

namespace Published3.Links.ExtendedRogers

/-- **The extended Rogers dilogarithm.**  The extended Rogers dilogarithm of a flattening
`(z; p, q)` is the class modulo `π²` of its lift to a complex number. -/
theorem extendedRogers_eq (F : FlattenedBloch.Flattening) :
    FiniteTypeFoundations.extendedRogers F =
      (FiniteTypeFoundations.rogersLift F.z.1 F.p F.q : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) :=
  rfl

end Published3.Links.ExtendedRogers
