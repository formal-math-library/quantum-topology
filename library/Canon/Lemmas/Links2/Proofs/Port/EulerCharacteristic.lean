import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.Port.Notions.Manifold.EulerCharacteristic

/-!
# The Euler characteristic of the proofs and the official one

`Port.eulerCharacteristic` is Mathlib's homological Euler characteristic of the integral singular
chain complex of a space.  The official `AlgebraicTopology.eulerCharacteristic` is the alternating
sum of the Betti numbers.  They are the same integer for every space, also where infinitely many
Betti numbers do not vanish or one of them is infinite.

## Main results

* `Published2.Links.Port.eulerCharacteristic_eq`: the two numbers agree.
-/

namespace Published2.Links.Port

/-- The Euler characteristic of the proofs and the official one agree for every topological
space. -/
theorem eulerCharacteristic_eq (X : Type) [TopologicalSpace X] :
    _root_.Port.eulerCharacteristic X = AlgebraicTopology.eulerCharacteristic X :=
  (AlgebraicTopology.eulerCharacteristic_eq_other X).symm

end Published2.Links.Port
