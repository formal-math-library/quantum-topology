import Canon.Lemmas.DrinfeldCategory.Regular
import Canon.Published2.DrinfeldCategory.Regular

/-!
# The regular module of a Lie algebra over the formal power series

The proofs about associators use the module `TopologicallyFreeLieModule.regular`, on which a Lie
algebra acts by the extension to its enveloping algebra of the left multiplications. It is the
official regular module.

## Main result

* `Published2.Links.DrinfeldCategory.regular_eq`
-/

universe u

namespace Published2.Links.DrinfeldCategory

/-- **The regular module of the proofs is the official one**, for every Lie algebra whose enveloping
algebra is free. -/
theorem regular_eq (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]
    [Module.Free k (UniversalEnvelopingAlgebra k g)] :
    TopologicallyFreeLieModule.regular k g = Published2.DrinfeldCategory.regular k g :=
  rfl

end Published2.Links.DrinfeldCategory
