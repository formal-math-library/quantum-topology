/-
Locally constant functions on the moduli space of flat SU(2)-connections in genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalRatio
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Tip

/-!
# Locally constant functions in genus two

A continuous function on the moduli space of flat `SU(2)`-connections on a closed surface of genus
two is locally constant if it is so near the irreducible classes.

## Main results

* `FurtherTheory.Faithful.extendsConstants_genusTwo`
-/

namespace FurtherTheory.Faithful

/-- **Locally constant functions extend** over the reducible classes in genus two. -/
theorem extendsConstants_genusTwo : ExtendsConstants 2 2 0 :=
  HasConeCharts.extendsConstants Tip.hasConeChart

end FurtherTheory.Faithful
