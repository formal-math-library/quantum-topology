/-
The tuples of distinct complex numbers form the configuration space of the plane.
-/
import Canon.Lemmas.KZ.ConfigurationTransport
import Canon.Topology.ConfigurationSpace.Maps

/-!
# Tuples of distinct complex numbers and the configuration space

`KZ.distinctTuples n` is the set of the tuples of `n` distinct complex numbers, in `ℂⁿ`.  The
official `TopCat.configurationSpace (Fin n) ℂ` is the space of the injective maps from `Fin n` to
`ℂ`.

## Main results

* `Published2.Links.KZ.distinctTuples_eq_range`: the distinct tuples are the configurations.
* `Published2.Links.KZ.distinctTuplesHomeo`: the two spaces are homeomorphic, a tuple going to
  itself.
-/

open _root_.KZ

namespace Published2.Links.KZ

/-- **The distinct tuples are the configurations**: a tuple of `n` complex numbers lies in
`distinctTuples n` exactly when it is a point of the configuration space of the maps from `Fin n`
to `ℂ`, for every `n`. -/
theorem distinctTuples_eq_range (n : ℕ) :
    distinctTuples n = Set.range fun z : TopCat.configurationSpace (Fin n) ℂ => z.1 :=
  Subtype.range_coe.symm

/-- The space of the tuples of `n` distinct complex numbers is homeomorphic to the configuration
space of the maps from `Fin n` to `ℂ`. -/
noncomputable def distinctTuplesHomeo (n : ℕ) :
    distinctTuples n ≃ₜ TopCat.configurationSpace (Fin n) ℂ :=
  Homeomorph.refl _

/-- The homeomorphism sends a tuple to itself. -/
@[simp]
theorem coe_distinctTuplesHomeo {n : ℕ} (z : distinctTuples n) :
    (distinctTuplesHomeo n z).1 = z.1 :=
  rfl

end Published2.Links.KZ
