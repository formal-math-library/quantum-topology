import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnLinking
import Canon.Published2.ParenthesizedDiagram.CrossingSum

/-!
# The crossings between two components

`Kontsevich.ParenthesizedDiagram.mixedWrithe` is the official sum of the signs of the crossings
between two components of a diagram.

## Main results

* `Published2.Links.CrossingSum.mixedWrithe_eq`
-/

namespace Published2.Links.CrossingSum

/-- The two sums of the signs of the crossings between two components agree. -/
theorem mixedWrithe_eq {k : ℕ} (D : Kontsevich.ParenthesizedDiagram k) (a b : Fin k) :
    D.mixedWrithe a b = ParenthesizedDiagram.crossingSum D a b := by
  rw [Kontsevich.ParenthesizedDiagram.mixedWrithe, List.sum_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases D.levels[j] with
  | crossing pos t i =>
    refine if_congr Iff.rfl ?_ rfl
    cases pos <;> cases D.isUp (j, i) <;> cases D.isUp (j, i + 1) <;> rfl
  | _ => rfl

end Published2.Links.CrossingSum
