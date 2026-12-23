/-
The first Pontryagin number: the integral of the proofs and the official number.
-/
import Canon.Published2.BordismGroup.PontryaginHom

/-!
# The first Pontryagin number

The proofs integrate over a closed oriented four-manifold the first Pontryagin form that they get
from an embedding of the tangent bundle in a trivial bundle by coordinates.  The integral is the
official first Pontryagin number, for all closed oriented four-manifolds, and the homomorphism that
it gives on the bordism group of dimension four is the official one.

## Main results

* `Published2.Links.Bordism.pontryaginIntegral_eq`: the numbers agree.
* `Published2.Links.Bordism.pontryaginHom_eq`: the homomorphisms agree.
-/

namespace Published2.Links.Bordism

/-- **The first Pontryagin number.**  The integral of the proofs is the official first Pontryagin
number of every closed oriented four-manifold. -/
theorem pontryaginIntegral_eq : BordismB.pontryaginIntegral = Bordism.pontryaginNumber :=
  funext fun M => (Bordism.pontryaginNumber_eq_pontryaginIntegral M).symm

/-- **The first Pontryagin number on the bordism group.**  The homomorphism of the proofs is the
official one. -/
theorem pontryaginHom_eq : BordismB.pontryaginHom = BordismGroup.pontryaginHom := by
  unfold BordismB.pontryaginHom BordismGroup.pontryaginHom
  simp only [pontryaginIntegral_eq]

end Published2.Links.Bordism
