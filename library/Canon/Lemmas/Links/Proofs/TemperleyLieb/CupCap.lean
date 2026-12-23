import Canon.Lemmas.TemperleyLieb.FusionStep
import Canon.Published2.PlanarDiagram

/-!
# The cup and the cap in two versions

The fusion of Jones–Wenzl elements uses the diagrams `TemperleyLiebB.Diagram.cup` and
`TemperleyLiebB.Diagram.cap`. They are the cup `Published2.PlanarDiagram.cup` and the cap
`Published2.PlanarDiagram.cap`.

## Main results

* `Published.Links.TemperleyLieb.cup_eq`
* `Published.Links.TemperleyLieb.cap_eq`
-/

namespace Published.Links.TemperleyLieb

open TemperleyLiebB

/-- The cup `TemperleyLiebB.Diagram.cup` is equal to `Published2.PlanarDiagram.cup`. -/
theorem cup_eq : Diagram.cup = Published2.PlanarDiagram.cup := by
  decide

/-- The cap `TemperleyLiebB.Diagram.cap` is equal to `Published2.PlanarDiagram.cap`. -/
theorem cap_eq : Diagram.cap = Published2.PlanarDiagram.cap := by
  decide

end Published.Links.TemperleyLieb
