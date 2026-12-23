/-
The sweep of the full twist of a row of strands draws the official full twist.
-/
import Canon.Export.CGP.TwistPower
import Canon.Lemmas.CGP.Sweep.Words

/-!
# The sweep of a full twist

In the proofs the full twist of the strands of a row `m`, next to the straight strands of a row `l`,
is drawn event by event by the sweep `RibbonDiagramB.Sweep.fullTwist`.  The official
`Export.twistPower` twists the whole row at once.

## Main result

* `Published2.Links.RibbonGraph.realizes_twistPower`: the sweep draws the official full twist or its
  inverse.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published2.Links.RibbonGraph

open RibbonDiagramB (IsotopicB Row Sweep)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The sweep of a full twist draws the official full twist**: for all rows `m` and `l` its
diagram is isotopic to `1` or `-1` full twists of the row `m` with the straight strands of `l` on
the right, up to rebracketings of the rows at the bottom and at the top. -/
theorem realizes_twistPower (o : Bool) (m l : List (C × Bool)) :
    (Sweep.fullTwist o m l).Realizes
      (Row.mk (Export.twistPower (Row.flat m) (if o then -1 else 1))) (Row.flat l) := by
  refine (Sweep.realizes_fullTwist o m l).congr ?_
  cases o
  · exact (Row.sound (IsotopicB.id_comp _)).symm
  · exact (Row.sound (IsotopicB.id_comp _)).symm

end Published2.Links.RibbonGraph
