import Canon.Lemmas.Links2.Graph.Examples
import Canon.Published2.GraphMap.Basic

/-!
# A map of the rose with two petals
-/

namespace Published2

/-- Every list of oriented edges is an edge path of a rose. -/
theorem Graph.isEdgePath_rose {ι : Type*} (p : List (ι × Bool)) (x y : Unit) :
    Graph.IsEdgePath (Graph.rose ι) x p y := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih => exact ⟨rfl, ih _⟩

/-- The self-map of the rose with the petals `a = false` and `b = true` that takes `a` to
`b a b⁻¹ a` and `b` to `a`. -/
def GraphMap.exampleMap : GraphMap (Graph.rose Bool) (Graph.rose Bool) where
  onVertex x := x
  onEdge
    | (false, true) => [(true, true), (false, true), (true, false), (false, true)]
    | (false, false) => [(false, false), (true, true), (false, false), (true, false)]
    | (true, true) => [(false, true)]
    | (true, false) => [(false, false)]
  isEdgePath_onEdge _ := Graph.isEdgePath_rose _ _ _
  onEdge_reverse
    | (false, true) => rfl
    | (false, false) => rfl
    | (true, true) => rfl
    | (true, false) => rfl

end Published2
