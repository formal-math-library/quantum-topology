/-
The fusion rules of quantum `SU(2)` at level four.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Examples
import Canon.CategoryTheory.Monoidal.Fusion.RankFive
import Canon.Lemmas.FSymbol.SU2Four

/-!
# The fusion rules of `SU(2)₄`

`FSymbol.SU2Four.fusion a b c` says that the label `c` occurs in the product of the labels `a` and
`b`.  The official `AffineSl2.fusionCoeff` gives the multiplicity at every level.  At level four the
multiplicity is one for the labels that occur and zero for the others, and it is also the entry of
the official table `FusionTable.su2Four`.

## Main results

* `Published3.Links.fusionCoeff_four`: the fusion rules agree with the official multiplicities.
* `Published3.Links.su2Four_apply`: they agree with the official table.
-/

namespace Published3.Links

/-- The multiplicity of `c` in the product of `a` and `b` at level four is one if `c` occurs there,
and zero otherwise. -/
theorem fusionCoeff_four (a b c : Fin 5) :
    AffineSl2.fusionCoeff 4 a b c = if FSymbol.SU2Four.fusion a b c then 1 else 0 := by
  revert a b c
  decide

/-- The entry of the official table of level four for the labels `a`, `b` and `c` is one if `c`
occurs in the product of `a` and `b`, and zero otherwise. -/
theorem su2Four_apply (a b c : Fin 5) :
    FusionTable.su2Four a c b = if FSymbol.SU2Four.fusion a b c then 1 else 0 := by
  revert a b c
  decide

end Published3.Links
