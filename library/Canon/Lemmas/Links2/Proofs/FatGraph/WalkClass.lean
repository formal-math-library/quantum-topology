/-
The class of a closed edge path in a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.EulerCount
import Canon.Lemmas.Surface.FatGraph.WalkClass
import Canon.Published2.EdgePathGroup.Basic

/-!
# Classes of closed edge paths in fat graphs

The vertices and the darts of a fat graph form a quiver, in which a dart runs from its tail to the
tail of its reverse.  A closed edge path is an element of the official edge-path group of this
quiver, in which a dart followed by its reverse is trivial, and its class in the fundamental group
of the space of the graph is the one of the proofs.

## Main definitions

* `Published2.Links.FatGraph.DartQuiver`: the quiver of vertices and darts.
* `Published2.Links.FatGraph.Backtrack`: the pairs of a dart followed by its reverse and the path
  that stays at its tail.
* `Published2.Links.FatGraph.dartClass`: the paths along the darts.
* `Published2.Links.FatGraph.walkWord`: an edge path as a morphism of the free groupoid.

## Main results

* `Published2.Links.FatGraph.toClass_eq`
-/

open CategoryTheory Surface

noncomputable section

namespace Published2.Links.FatGraph

variable (G : Surface.FatGraph)

/-- The vertices of a fat graph, as the objects of the quiver whose arrows are the darts. -/
def DartQuiver : Type := G.Vertex

/-- A dart runs from its tail to the tail of its reverse. -/
instance : Quiver (DartQuiver G) :=
  ⟨fun a b => {d : G.Dart // G.tail d = a ∧ G.tail (G.τ d) = b}⟩

variable {G}

/-- A dart as an arrow. -/
def arrow (d : G.Dart) :
    (show DartQuiver G from G.tail d) ⟶ (show DartQuiver G from G.tail (G.τ d)) :=
  ⟨d, rfl, rfl⟩

/-- The vertex at the tail of a dart, in the free groupoid on the quiver. -/
abbrev vertex (d : G.Dart) : Quiver.FreeGroupoid (DartQuiver G) :=
  (Quiver.FreeGroupoid.of (DartQuiver G)).obj (show DartQuiver G from G.tail d)

/-- A dart as an edge path of length one. -/
abbrev edge (d : G.Dart) : vertex d ⟶ vertex (G.τ d) :=
  (Quiver.FreeGroupoid.of (DartQuiver G)).map (arrow d)

/-- Two darts of one vertex have the same tail. -/
theorem vertex_eq {u v : G.Dart} (h : G.SameVertex u v) : vertex u = vertex v :=
  congrArg (Quiver.FreeGroupoid.of (DartQuiver G)).obj (FatGraph.tail_eq_iff.2 h)

variable (G) in
/-- The 2-cells that make a dart and its reverse inverse to each other: a dart followed by its
reverse, with the path that stays at the tail of the dart. -/
inductive Backtrack : HomRel (Quiver.FreeGroupoid (DartQuiver G))
  | intro (d : G.Dart) : Backtrack (edge d ≫ edge (G.τ d))
      (eqToHom (congrArg vertex (G.τ_τ d).symm))

/-- The point of the space of the graph at a vertex. -/
def vertexPoint (v : G.Vertex) : G.Space :=
  Quotient.lift (fun d : G.Dart => FatGraph.Space.mk d 0)
    (fun _ _ h => FatGraph.SameVertex.mk_zero_eq h) v

variable (G) in
/-- The point of the space of the graph at a vertex and the class of the path along a dart. -/
def dartClass : DartQuiver G ⥤q FundamentalGroupoid G.Space where
  obj v := ⟨vertexPoint v⟩
  map e := Path.Homotopic.Quotient.mk ((FatGraph.isWalk_singleton e.1).toPath.cast
    (congrArg vertexPoint e.2.1.symm) (congrArg vertexPoint e.2.2.symm))

/-- An edge path as a morphism of the free groupoid on the quiver of darts. -/
def walkWord : ∀ {l : List G.Dart} {u v : G.Dart}, G.IsWalk u l v → (vertex u ⟶ vertex v)
  | [], _, _, h => eqToHom (vertex_eq h)
  | a :: _, _, _, h => eqToHom (vertex_eq h.1) ≫ edge a ≫ walkWord h.2

/-- The class of the path along a dart. -/
private theorem dartClass_arrow (d : G.Dart) :
    (dartClass G).map (arrow d) =
      Path.Homotopic.Quotient.mk (FatGraph.isWalk_singleton d).toPath :=
  rfl

/-- The path along a dart. -/
private theorem lift_edge (d : G.Dart) :
    (Quiver.FreeGroupoid.lift (dartClass G)).map (edge d) =
      Path.Homotopic.Quotient.mk (FatGraph.isWalk_singleton d).toPath :=
  (Category.id_comp _).trans (dartClass_arrow d)

/-- A constant path between equal points is the identity of the fundamental groupoid. -/
private theorem eqToHom_eq_mk {X : Type*} [TopologicalSpace X] {x y : FundamentalGroupoid X}
    (h : x = y) (p : Path x.as y.as) (hp : ∀ t, p t = x.as) :
    eqToHom h = Path.Homotopic.Quotient.mk p := by
  subst h
  obtain rfl : p = Path.refl x.as := Path.ext (funext hp)
  rfl

/-- The path that stays at a vertex. -/
private theorem lift_eqToHom {u v : G.Dart} (h : G.SameVertex u v) :
    (Quiver.FreeGroupoid.lift (dartClass G)).map (eqToHom (vertex_eq h)) =
      Path.Homotopic.Quotient.mk (FatGraph.IsWalk.toPath (l := []) h) :=
  (eqToHom_map _ _).trans (eqToHom_eq_mk _ _ (FatGraph.IsWalk.toPath_nil h))

/-- The paths along darts make up the path of the proofs. -/
theorem lift_walkWord : ∀ {l : List G.Dart} {u v : G.Dart} (h : G.IsWalk u l v),
    (Quiver.FreeGroupoid.lift (dartClass G)).map (walkWord h) =
      Path.Homotopic.Quotient.mk h.toPath
  | [], _, _, h => lift_eqToHom h
  | a :: l, u, v, h => by
    rw [walkWord, Functor.map_comp, Functor.map_comp, lift_eqToHom h.1, lift_edge,
      lift_walkWord h.2]
    have h1 := FatGraph.IsWalk.homotopic_toPath_append (FatGraph.isWalk_singleton a) h.2
    have h2 := FatGraph.IsWalk.homotopic_toPath_append (G := G) (l := []) (u := u) (v := a) h.1
      ((FatGraph.isWalk_singleton a).append h.2)
    exact (Quotient.sound (h2.trans (Path.Homotopic.hcomp (.refl _) h1))).symm

/-- A dart followed by its reverse is homotopic to the path that stays at the tail of the dart. -/
theorem lift_backtrack (a b : Quiver.FreeGroupoid (DartQuiver G)) (p q : a ⟶ b)
    (h : Backtrack G p q) : (Quiver.FreeGroupoid.lift (dartClass G)).map p =
      (Quiver.FreeGroupoid.lift (dartClass G)).map q := by
  obtain ⟨d⟩ := h
  have hd : G.SameVertex d (G.τ (G.τ d)) := (G.τ_τ d).symm ▸ FatGraph.SameVertex.refl G d
  have h1 := FatGraph.IsWalk.homotopic_toPath_append (FatGraph.isWalk_singleton d)
    (FatGraph.isWalk_singleton (G.τ d))
  have h2 := FatGraph.IsWalk.homotopic_toPath (l := []) hd
    ((FatGraph.isWalk_singleton d).append (FatGraph.isWalk_singleton (G.τ d)))
    (Relation.EqvGen.symm _ _ (.rel _ _ (.intro [] [] d)))
  rw [Functor.map_comp, lift_edge, lift_edge]
  exact (Quotient.sound (h2.trans h1)).symm.trans (lift_eqToHom hd).symm

/-- **The class of a closed edge path**: `Surface.FatGraph.IsWalk.toClass` is the class that the
official homomorphism `Published2.QuiverEdgePathGroup.toFundamentalGroup` gives to the edge path, in
the edge-path group of the graph whose arrows are the darts, for every closed edge path in a fat
graph. -/
theorem toClass_eq {l : List G.Dart} {u : G.Dart} (h : G.IsWalk u l u) :
    h.toClass = QuiverEdgePathGroup.toFundamentalGroup (dartClass G) lift_backtrack (G.tail u)
      ((CategoryTheory.Quotient.functor (Backtrack G)).map (walkWord h)) :=
  (lift_walkWord h).symm

end Published2.Links.FatGraph
