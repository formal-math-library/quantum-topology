/-
The topology of the moduli space of flat SU(2)-connections in genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliChart
import Canon.Lemmas.FurtherProofs.LaszloCone.Phases

/-!
# The moduli space of genus two

All points of the moduli space of flat `SU(2)`-connections on a surface of genus two have conical
charts, so the irreducible classes are dense and form a connected space.

## Main results

* `FurtherTheory.Faithful.Tip.dense_irreducibleModuli`: the irreducible classes are dense.
* `FurtherTheory.Faithful.Tip.locallyConnectedSpace_moduli`: the moduli space is locally connected.
* `FurtherTheory.Faithful.Tip.preconnectedSpace_irreducibleModuli`: the irreducible classes form a
  connected space.
-/

open FlatConnection QuantumRep.SUn

namespace FurtherTheory.Faithful.Tip

/-- The classes of irreducible representations are dense. -/
theorem dense_irreducibleModuli : Dense (irreducibleModuli 2 2 0) :=
  HasConeCharts.dense hasConeChart

/-- The moduli space is locally connected. -/
theorem locallyConnectedSpace_moduli : LocallyConnectedSpace (SpecialUnitaryModuli 2 2 0) :=
  HasConeCharts.locallyConnectedSpace hasConeChart

/-- The irreducible classes form a connected space. -/
theorem preconnectedSpace_irreducibleModuli : PreconnectedSpace (irreducibleModuli 2 2 0) :=
  HasConeCharts.preconnectedSpace hasConeChart le_rfl two_pos

end FurtherTheory.Faithful.Tip
