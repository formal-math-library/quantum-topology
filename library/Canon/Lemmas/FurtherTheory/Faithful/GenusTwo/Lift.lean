/-
Lifts to the prequantum line bundle for flat SU(2)-connections in genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Tip
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ReducibleModuli

/-!
# Lifts to the prequantum line bundle in genus two

The mapping classes and the twists by characters act on the moduli space of flat `SU(2)`-connections
on a closed surface of genus two.  These actions have lifts to the prequantum line bundle that
preserve its connection.

## Main results

* `FurtherTheory.Faithful.hasPhaseFunctions_genusTwo`: the moduli space near its reducible classes.
* `FurtherTheory.Faithful.nonempty_bundleLift_smul_genusTwo`: the lifts of the mapping classes.
* `FurtherTheory.Faithful.nonempty_bundleLift_isTwist_genusTwo`: the lifts of the twists.
-/

open QuantumRep.SUn FlatConnection

namespace FurtherTheory.Faithful

/-- Phases along the smooth curves of representations come near reducible classes from functions. -/
theorem hasPhaseFunctions_genusTwo : HasPhaseFunctions 2 2 0 :=
  HasConeCharts.hasPhaseFunctions Tip.hasConeChart

variable {Q : QuantumModuli 2 2 0}

/-- **The mapping classes lift to the prequantum line bundle** in genus two. -/
theorem nonempty_bundleLift_smul_genusTwo (α : SurfaceGroupExtension.centreAut 2) :
    Nonempty (Q.BundleLift fun m m' => m' = α • m) :=
  hasPhaseFunctions_genusTwo.nonempty_bundleLift_smul α

/-- **The twists by characters lift to the prequantum line bundle** in genus two. -/
theorem nonempty_bundleLift_isTwist_genusTwo (χ : Fin 2 × Fin 2 → ZMod 2) :
    Nonempty (Q.BundleLift (QuantumModuli.IsTwist χ)) :=
  hasPhaseFunctions_genusTwo.nonempty_bundleLift_isTwist χ

end FurtherTheory.Faithful
