/-
Cabling of invertible series over tensor powers of an enveloping algebra.
-/
import Canon.Lemmas.Lie.Cabling.Units
import Canon.Published2.EnvelopingCabling

/-!
# Cabling of invertible series

The proofs cable an invertible power series over a tensor power of an enveloping algebra by
`UniversalEnvelopingAlgebra.seriesPullU`.  This is the official cabling of the tensor powers,
`Published2.EnvelopingCabling.cabling`, in every coefficient.

## Main results

* `Published2.Links.Lie.pull_eq_cabling`: the cabling of the proofs is the official one.
* `Published2.Links.Lie.seriesPullU_eq`: the same for invertible series.
-/

open scoped TensorProduct

namespace Published2.Links.Lie

open UniversalEnvelopingAlgebra Published2.EnvelopingCabling

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The cabling maps of the tensor powers of an enveloping algebra agree, for every partial map of
the factors. -/
theorem pull_eq_cabling (f : κ → Option ι) : pull k g f = cabling k g f :=
  rfl

/-- **Cabling of invertible series.**  An invertible power series over a tensor power of an
enveloping algebra is cabled by the official cabling of its coefficients. -/
theorem seriesPullU_eq (f : κ → Option ι) :
    seriesPullU k g f = Units.map (PowerSeries.map (cabling k g f).toRingHom).toMonoidHom :=
  rfl

end Published2.Links.Lie
