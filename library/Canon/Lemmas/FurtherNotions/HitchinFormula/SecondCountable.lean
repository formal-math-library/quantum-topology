/-
The moduli spaces of flat SU(n)-connections are second countable.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.Supplements.PrequantumIntegrality.Irreducible

/-!
# The topology of the moduli spaces

## Main results

* `FurtherNotions.HitchinFormula.secondCountableTopology_moduli`: the moduli spaces are second
  countable.
* `FurtherNotions.HitchinFormula.paracompactSpace_irreducibleModuli`: their irreducible loci are
  paracompact.
-/

open FlatConnection FurtherTheory.Faithful QuantumRep.SUn

namespace FurtherNotions.HitchinFormula

variable {g n : ℕ} {d : ZMod n}

/-- The moduli spaces are second countable. -/
theorem secondCountableTopology_moduli :
    SecondCountableTopology (SpecialUnitaryModuli g n d) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology (centralHolonomyVariety g (Matrix.specialUnitaryGroup (Fin n) ℂ)
      (specialUnitaryCentre n d)) := TopologicalSpace.Subtype.secondCountableTopology _
  exact isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology isOpenQuotientMap_mk.isOpenMap

/-- The irreducible loci are paracompact. -/
theorem paracompactSpace_irreducibleModuli : ParacompactSpace (irreducibleModuli g n d) := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have := secondCountableTopology_moduli (g := g) (n := n) (d := d)
  have := isOpen_irreducibleModuli (g := g) (n := n) (d := d) |>.locallyCompactSpace
  infer_instance

end FurtherNotions.HitchinFormula
