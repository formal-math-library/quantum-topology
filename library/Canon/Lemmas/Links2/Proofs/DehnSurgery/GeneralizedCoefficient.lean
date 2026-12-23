/-
Primitive Dehn surgery coefficients as generalized ones, in the two forms.
-/
import Canon.Lemmas.Links2.Proofs.DehnSurgery.PrimitiveCoefficient
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation
import Canon.Published2.DehnFilling.GeneralizedCoefficient

/-!
# Primitive coefficients in the sphere of generalized coefficients

The proofs and the official definition send a primitive Dehn surgery coefficient to the same point
of `ℝ² ∪ {∞}`.

## Main result

* `Published2.Links.DehnSurgery.toReal_eq_toGeneralized`: the comparison.
-/

namespace Published2.Links.DehnSurgery

/-- **The generalized coefficient of a primitive Dehn surgery coefficient is the same in the two
forms**: `∞` is sent to `∞` and a pair of coprime integers to the same pair of real numbers, by
`Canon.PrimitiveSurgeryCoefficient.toReal` and by `Published2.DehnFilling.toGeneralized`. -/
theorem toReal_eq_toGeneralized (d : Canon.PrimitiveSurgeryCoefficient) :
    d.toReal = Published2.DehnFilling.toGeneralized (primitiveCoefficientEquiv d) := by
  cases d <;> rfl

end Published2.Links.DehnSurgery
