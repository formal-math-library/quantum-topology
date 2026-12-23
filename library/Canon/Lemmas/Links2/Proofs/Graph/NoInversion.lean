/-
Actions on simple graphs without inversions.
-/
import Canon.Lemmas.Links2.Graph.Dart
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Canon.Published2.Graph.Action

/-!
# Actions on simple graphs without inversions

The proof that an action on a tree splits the group uses simple graphs and an action on the
vertices that respects adjacency.  Such an action is the same as an action on the graph with
oriented edges that belongs to the simple graph, and it exchanges the ends of no edge exactly when
it is an action without inversions.

## Main definition

* `Published2.Links.Graph.dartAction`: the action on the oriented edges of a simple graph.

## Main results

* `Published2.Links.Graph.preservesAdj_iff`
* `Published2.Links.Graph.noInversion_iff`
-/

namespace Published2.Links.Graph

open Published2.Graph Canon.TreeSplitting

universe u v

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}

/-- A group that acts on the vertices of a simple graph and respects adjacency acts on its oriented
edges. -/
abbrev dartAction (h : PreservesAdj G T) : MulAction G T.Dart where
  smul g e := ⟨(g • e.fst, g • e.snd), h g e.adj⟩
  one_smul _ := SimpleGraph.Dart.ext _ _ (Prod.ext (one_smul G _) (one_smul G _))
  mul_smul g g' _ := SimpleGraph.Dart.ext _ _ (Prod.ext (mul_smul g g' _) (mul_smul g g' _))

/-- In an action on a graph an element moves an oriented edge by moving its two ends. -/
theorem smul_dart_eq [MulAction G T.Dart] (h : IsAction G (ofSimpleGraph T)) (g : G) (e : T.Dart) :
    (g • e).toProd = (g • e.fst, g • e.snd) :=
  Prod.ext ((congrArg (fun d : T.Dart => d.snd) (h.reverse_smul g e)).trans
    (h.target_smul g e.symm)) (h.target_smul g e)

/-- An action on the vertices of a simple graph respects adjacency exactly when it belongs to an
action on the graph. -/
theorem preservesAdj_iff :
    PreservesAdj G T ↔ ∃ _ : MulAction G T.Dart, IsAction G (ofSimpleGraph T) := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ g x y hxy => ?_⟩
  · let _ := dartAction h
    exact ⟨inferInstance, fun _ _ => rfl, fun _ _ => rfl⟩
  · have := (g • (⟨(x, y), hxy⟩ : T.Dart)).adj
    rwa [smul_dart_eq h] at this

/-- An action on a simple graph exchanges the ends of no edge exactly when it is an action without
inversions. -/
theorem noInversion_iff [MulAction G T.Dart] (h : IsAction G (ofSimpleGraph T)) :
    NoInversion G T ↔ ActsWithoutInversions G (ofSimpleGraph T) := by
  refine ⟨fun hT => ⟨h, fun g e he => ?_⟩, fun hT g x y hxy hx hy => ?_⟩
  · have := (smul_dart_eq h g e).symm.trans (congrArg SimpleGraph.Dart.toProd he)
    exact hT g e.adj (congrArg Prod.fst this) (congrArg Prod.snd this)
  · refine hT.smul_ne_reverse g ⟨(x, y), hxy⟩ (SimpleGraph.Dart.ext _ _ ?_)
    rw [smul_dart_eq h, hx, hy]
    rfl

end Published2.Links.Graph
