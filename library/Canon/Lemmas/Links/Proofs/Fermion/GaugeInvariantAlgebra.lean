import Canon.Lemmas.Quantum.HallConductance.TorusModel
import Canon.Published.Fermion.GaugeInvariantAlgebra

/-!
# The charge-conserving observables of a set of sites of a torus

The observables `Quantum.HallTorus.chargedNet` of lattice fermions on a torus, which are supported
at a set of sites and conserve the total charge, are the gauge-invariant algebra
`Published.Fermion.gaugeInvariantAlgebra` of the modes at these sites.

## Main results

* `Published.Links.GaugeInvariantAlgebra.chargedNet_eq`: the two algebras are equal.
-/

namespace Published.Links.GaugeInvariantAlgebra

open Quantum

/-- **The two algebras agree.** For every set `S` of sites of the torus with side `L` and `m` modes
at each site, the algebra `Quantum.HallTorus.chargedNet L m S` is the gauge-invariant algebra
`Published.Fermion.gaugeInvariantAlgebra` of the modes at the sites in `S`. -/
theorem chargedNet_eq (L m : ℕ) (S : Finset (Fin 2 → ZMod L)) :
    HallTorus.chargedNet L m S = Fermion.gaugeInvariantAlgebra (HallTorus.siteModes S) :=
  rfl

end Published.Links.GaugeInvariantAlgebra
