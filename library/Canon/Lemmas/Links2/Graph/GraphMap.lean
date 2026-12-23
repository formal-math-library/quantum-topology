import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.GraphMap.Basic

/-!
# Images of edge paths, identity and composition of maps of graphs
-/

namespace Published2.GraphMap

variable {V L W K U J : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} {Θ : LinkGraph U J}

/-- The image of a concatenation is the concatenation of the images. -/
theorem mapPath_append (f : GraphMap Γ Δ) (p q : List L) :
    f.mapPath (p ++ q) = f.mapPath p ++ f.mapPath q := by
  simp [mapPath]

/-- The image of a path of length one is the path of its edge. -/
theorem mapPath_singleton (f : GraphMap Γ Δ) (e : L) : f.mapPath [e] = f.onEdge e := by
  simp [mapPath]

/-- The image of the path of length zero has length zero. -/
theorem mapPath_nil (f : GraphMap Γ Δ) : f.mapPath [] = [] := rfl

/-- The image of a path with a first edge. -/
theorem mapPath_cons (f : GraphMap Γ Δ) (e : L) (p : List L) :
    f.mapPath (e :: p) = f.onEdge e ++ f.mapPath p := by
  simp [mapPath]

/-- The image of an edge path is an edge path between the images of its ends. -/
theorem isEdgePath_mapPath (f : GraphMap Γ Δ) {x y : V} {p : List L}
    (h : Graph.IsEdgePath Γ x p y) :
    Graph.IsEdgePath Δ (f.onVertex x) (f.mapPath p) (f.onVertex y) := by
  induction p generalizing x with
  | nil => exact congrArg f.onVertex h
  | cons e p ih =>
    rw [mapPath_cons, Graph.isEdgePath_append]
    exact ⟨_, h.1 ▸ f.isEdgePath_onEdge e, ih h.2⟩

/-- The image of the inverse path is the inverse of the image. -/
theorem mapPath_inverse (f : GraphMap Γ Δ) (p : List L) :
    f.mapPath (Graph.inverse Γ p) = Graph.inverse Δ (f.mapPath p) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [Graph.inverse_cons, mapPath_append, mapPath_singleton, mapPath_cons f e,
      Graph.inverse_append, ih, f.onEdge_reverse]

/-- The paths of an edge and of its reverse have the same length. -/
theorem length_onEdge_reverse (f : GraphMap Γ Δ) (e : L) :
    (f.onEdge (Γ.reverse e)).length = (f.onEdge e).length := by
  rw [f.onEdge_reverse, Graph.inverse, List.length_reverse, List.length_map]

/-- The identity map of a graph: every edge is its own path. -/
def id (Γ : LinkGraph V L) : GraphMap Γ Γ where
  onVertex x := x
  onEdge e := [e]
  isEdgePath_onEdge _ := ⟨rfl, rfl⟩
  onEdge_reverse _ := rfl

/-- The composite of two maps of graphs, first `f` and then `g`. -/
def comp (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) : GraphMap Γ Θ where
  onVertex x := g.onVertex (f.onVertex x)
  onEdge e := g.mapPath (f.onEdge e)
  isEdgePath_onEdge e := g.isEdgePath_mapPath (f.isEdgePath_onEdge e)
  onEdge_reverse e := by rw [f.onEdge_reverse, mapPath_inverse]

/-- The image of a path under the identity is the path itself. -/
theorem mapPath_id (p : List L) : (id Γ).mapPath p = p := by
  simp [mapPath, id]

/-- The image of a path under a composite is the image of its image. -/
theorem mapPath_comp (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) (p : List L) :
    (g.comp f).mapPath p = g.mapPath (f.mapPath p) := by
  simp [mapPath, comp, List.flatMap_assoc]

/-- Composition is associative. -/
theorem comp_assoc {T I : Type*} {Ξ : LinkGraph T I} (h : GraphMap Θ Ξ) (g : GraphMap Δ Θ)
    (f : GraphMap Γ Δ) : (h.comp g).comp f = h.comp (g.comp f) :=
  GraphMap.ext rfl (funext fun e => mapPath_comp h g (f.onEdge e))

/-- The identity is a left unit. -/
theorem id_comp (f : GraphMap Γ Δ) : (id Δ).comp f = f :=
  GraphMap.ext rfl (funext fun _ => mapPath_id _)

/-- The identity is a right unit. -/
theorem comp_id (f : GraphMap Γ Δ) : f.comp (id Γ) = f :=
  GraphMap.ext rfl (funext fun _ => mapPath_singleton f _)

end Published2.GraphMap
