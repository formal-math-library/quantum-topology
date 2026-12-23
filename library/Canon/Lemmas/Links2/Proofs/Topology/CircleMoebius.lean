/-
The Möbius homeomorphisms of the circle, in the proofs and in the library.
-/
import Canon.Lemmas.Topology.CirclePower
import Canon.Published2.DiscAutomorphism

/-!
# Möbius homeomorphisms of the circle

## Main statements

* `Published2.Links.Circle.moebius_eq_onCircle`: for every point of the open unit disc the Möbius
  homeomorphism of the circle of the proofs is the official one.
-/

namespace Published2.Links.Circle

/-- For every point `a` of the open unit disc the Möbius homeomorphism `Circle.moebius a` of the
unit circle is the official one. -/
theorem moebius_eq_onCircle (a : ℂ) (ha : ‖a‖ < 1) :
    _root_.Circle.moebius a ha = DiscAutomorphism.onCircle (Complex.UnitDisc.mk a ha) :=
  Homeomorph.ext fun z => Circle.ext (_root_.Circle.coe_moebius a ha z)

end Published2.Links.Circle
