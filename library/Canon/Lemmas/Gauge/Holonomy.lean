/-
Holonomies on the circle: the homomorphism from the fundamental group of the circle with a given
value on the loop running once around.
-/
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Holonomies on the circle

A flat connection with structure group `G` on the unit circle is given, up to gauge equivalence,
by its holonomy around the circle, an element `s` of `G`: its holonomy sends the class of a loop
of winding number `k` to `s ^ k`.

## Main definitions and results

* `Gauge.circleHolonomy z s`: the homomorphism from the fundamental group of the unit circle at
  `z` to `G` that takes the value `s` on the class of the loop running once counterclockwise
  around the circle.
* `Gauge.circleHolonomy_loop`: its value on the loop running `k` times around is `s ^ k`.
-/

namespace Gauge

variable {G : Type*} [Group G]

/-- The homomorphism from the fundamental group of the unit circle at `z` to the group `G` that
takes the value `s` on the class of the loop running once counterclockwise around the circle: a
class of winding number `k` goes to `s ^ k`. -/
noncomputable def circleHolonomy (z : Circle) (s : G) : FundamentalGroup Circle z →* G :=
  (zpowersHom G s).comp (Circle.fundamentalGroupEquiv z).toMonoidHom

/-- The values of the homomorphism on the circle: the power of `s` by the winding number. -/
theorem circleHolonomy_apply (z : Circle) (s : G) (γ : FundamentalGroup Circle z) :
    circleHolonomy z s γ = s ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv z γ) :=
  rfl

/-- The value of the homomorphism on the circle at the loop running `k` times around is
`s ^ k`. -/
theorem circleHolonomy_loop (a : ℝ) (s : G) (k : ℤ) :
    circleHolonomy (Circle.exp a) s
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k))) = s ^ k := by
  rw [circleHolonomy_apply, Circle.fundamentalGroupEquiv_loop]
  rfl

end Gauge
