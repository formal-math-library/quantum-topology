/-
The homomorphism from braids to the Hecke algebra in the computation of the skein value.
-/
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Published2.HeckeA.Crossing

/-!
# Braids in the Hecke algebra of the skein

The proofs compute the value of a closed braid through the homomorphism `Homfly.skeinBraidHom x s n`
from the braid group to the units of the Hecke algebra with parameter `s²`.  It is the official
homomorphism that sends every Artin generator to the positive crossing.

## Main results

* `Published2.Links.HeckeAlgebra.skeinBraidHom_eq`: the homomorphisms are equal.
-/

open Published2.HeckeA

namespace Published2.Links.HeckeAlgebra

variable {K : Type*} [Field K] (x s : Kˣ)

/-- The image `x s⁻¹ T i` of an Artin generator is the official positive crossing. -/
theorem skeinGen_eq (n : ℕ) (i : Fin (n - 1)) : Homfly.skeinGen x s n i = crossing s x i :=
  Units.ext rfl

/-- **The homomorphism from the braid group to the Hecke algebra of the skein is the official one**,
which sends every Artin generator to the positive crossing, for all units `x` and `s` of a field and
every number of strands. -/
theorem skeinBraidHom_eq (n : ℕ) : Homfly.skeinBraidHom x s n = crossingHom s x n :=
  Braid.BraidGroup.hom_ext fun i => by
    rw [Homfly.skeinBraidHom, crossingHom, Braid.BraidGroup.lift_σ, skeinGen_eq]
    exact (Braid.BraidGroup.lift_σ ..).symm

end Published2.Links.HeckeAlgebra
