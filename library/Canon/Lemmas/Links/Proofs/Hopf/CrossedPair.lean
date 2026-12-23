import Canon.Lemmas.Hopf.DoubleCenter.Action
import Canon.Published.Hopf.DoubleLift

/-!
# Crossed pairs and the universal property of the Drinfeld double

The commutation relation between an algebra map on a Hopf algebra and one on its dual is written in
the library in two ways, with the chosen representation of a coproduct as a sum
(`Hopf.DrinfeldDouble.Crossed`) and with linear maps on the tensor square
(`Published.DrinfeldDouble.IsCrossed`). The two relations are equivalent, and the algebra maps out
of the Drinfeld double that a pair with this relation gives are equal.

## Main results

* `Published.Links.CrossedPair.crossed_iff_isCrossed`: the two relations are equivalent.
* `Published.Links.CrossedPair.liftAlgHom_eq_lift`: the two algebra maps are equal.
-/

open Coalgebra

namespace Published.Links.CrossedPair

variable {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [Semiring A]
  [Algebra k A] {ρ : H →ₐ[k] A} {φ : Hopf.Dual k H →ₐ[k] A}

omit [FiniteDimensional k H] in
/-- **Crossed pairs.** The relation `Hopf.DrinfeldDouble.Crossed` between an algebra map on a Hopf
algebra and one on its dual is `Published.DrinfeldDouble.IsCrossed`. -/
theorem crossed_iff_isCrossed :
    Hopf.DrinfeldDouble.Crossed ρ φ ↔ DrinfeldDouble.IsCrossed ρ φ := by
  refine forall₂_congr fun h f => ?_
  have hl (x : H) : Hopf.translate k x 1 f = DrinfeldDouble.leftTranslates f x := by
    ext y
    simp [DrinfeldDouble.leftTranslates_apply]
  have hr (x : H) : Hopf.translate k 1 x f = DrinfeldDouble.rightTranslates f x := by
    ext y
    simp [DrinfeldDouble.rightTranslates_apply]
  rw [← (ℛ k h).eq]
  simp [hl, hr]

/-- **The universal property of the Drinfeld double.** The algebra map
`Hopf.DrinfeldDouble.liftAlgHom` out of the Drinfeld double of a finite-dimensional Hopf algebra
that a crossed pair gives is `Published.DrinfeldDouble.lift`. -/
theorem liftAlgHom_eq_lift (h : Hopf.DrinfeldDouble.Crossed ρ φ) :
    Hopf.DrinfeldDouble.liftAlgHom ρ φ h =
      DrinfeldDouble.lift ρ φ (crossed_iff_isCrossed.1 h) := rfl

end Published.Links.CrossedPair
