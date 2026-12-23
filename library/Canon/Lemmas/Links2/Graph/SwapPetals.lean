import Canon.Lemmas.Links2.Graph.ExampleMap

/-!
# The exchange of two petals
-/

namespace Published2.GraphMap

/-- The self-map of the rose with two petals that exchanges the petals. -/
def swapPetals : GraphMap (Graph.rose Bool) (Graph.rose Bool) where
  onVertex x := x
  onEdge e := [(!e.1, e.2)]
  isEdgePath_onEdge _ := Graph.isEdgePath_rose _ _ _
  onEdge_reverse _ := rfl

end Published2.GraphMap
