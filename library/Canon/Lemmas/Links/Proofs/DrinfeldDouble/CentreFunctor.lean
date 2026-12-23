import Canon.Lemmas.Links.Proofs.DrinfeldDouble.CentreBraiding
import Canon.Published.DrinfeldDouble.Center

/-!
# The functor from the representations of the Drinfeld double to the centre

The finite-dimensional representations of the Drinfeld double of `H` are sent to the centre of the
category of those of `H` by restriction to `H`, with a half-braiding on the restrictions. The
library has this functor twice, as `Hopf.DrinfeldDouble.centreFunctor` and as
`Published.DrinfeldDouble.toCenter`. The half-braidings are equal, and so are the functors.

## Main results

* `Published.Links.CentreFunctor.centreFunctor_eq`: the functors are equal.
-/

universe u

namespace Published.Links.CentreFunctor

variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **The functors `Hopf.DrinfeldDouble.centreFunctor` and `Published.DrinfeldDouble.toCenter` are
equal**, for every finite-dimensional Hopf algebra `H`: both send a representation of the Drinfeld
double to its restriction to `H` with the same half-braiding, and a morphism to the same linear
map. -/
theorem centreFunctor_eq :
    Hopf.DrinfeldDouble.centreFunctor k H = Published.DrinfeldDouble.toCenter := by
  unfold Hopf.DrinfeldDouble.centreFunctor Published.DrinfeldDouble.toCenter
  congr 1
  exact funext CentreBraiding.centreBraiding_eq

end Published.Links.CentreFunctor
