/-
The Möbius automorphisms of the disc in the two parts of the library.
-/
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap
import Canon.Published2.DiscAutomorphism

/-!
# Möbius automorphisms of the disc

`Canon.discShift w z` is the quotient `(z - w) / (1 - w̄ z)` for all complex numbers `w` and `z`.
For a point `w` of the open unit disc it restricts to the automorphism
`Published2.DiscAutomorphism.onDisc w` of the disc and to the homeomorphism
`Published2.DiscAutomorphism.onCircle w` of its boundary circle.

## Main results

* `Published2.Links.DiscAutomorphism.coe_onDisc`: the two agree on the open disc.
* `Published2.Links.DiscAutomorphism.coe_onCircle`: the two agree on the circle.
-/

open scoped Complex.UnitDisc

namespace Published2.Links.DiscAutomorphism

/-- On the open unit disc, `Canon.discShift a` is the Möbius automorphism of the point `a`. -/
theorem coe_onDisc (a z : 𝔻) :
    (Published2.DiscAutomorphism.onDisc a z : ℂ) = Canon.discShift a z :=
  rfl

/-- On the unit circle, `Canon.discShift a` is the Möbius homeomorphism of the point `a`. -/
theorem coe_onCircle (a : 𝔻) (z : Circle) :
    (Published2.DiscAutomorphism.onCircle a z : ℂ) = Canon.discShift a z :=
  rfl

end Published2.Links.DiscAutomorphism
