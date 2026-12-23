import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.Graph.Tree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Simple graphs as graphs with oriented edges

## Main definitions

* `Published2.Graph.ofSimpleGraph T`: the simple graph `T` with its darts as oriented edges.

## Main results

* `Published2.Graph.isTree_ofSimpleGraph_iff`: it is a tree if and only if `T` is.
-/

namespace Published2.Graph

variable {V : Type*} {T : SimpleGraph V} {x y : V}

/-- A simple graph, with its darts as oriented edges. -/
def ofSimpleGraph (T : SimpleGraph V) : LinkGraph V T.Dart where
  reverse := SimpleGraph.Dart.symm
  reverse_reverse := SimpleGraph.Dart.symm_symm
  reverse_ne := SimpleGraph.Dart.symm_ne
  target e := e.snd

theorem isEdgePath_darts (w : T.Walk x y) : IsEdgePath (ofSimpleGraph T) x w.darts y := by
  induction w with
  | nil => rfl
  | cons h w ih => exact ⟨rfl, ih⟩

theorem exists_darts_eq {p : List T.Dart} (h : IsEdgePath (ofSimpleGraph T) x p y) :
    ∃ w : T.Walk x y, w.darts = p := by
  induction p generalizing x with
  | nil =>
    obtain rfl : x = y := h
    exact ⟨.nil, rfl⟩
  | cons e p ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨w, rfl⟩ := ih h
    exact ⟨.cons e.adj w, rfl⟩

theorem isReduced_darts_iff (w : T.Walk x y) :
    IsReduced (ofSimpleGraph T) w.darts ↔ w.edges.IsChain (· ≠ ·) := by
  induction w with
  | nil => simp [IsReduced]
  | @cons u v _ h w ih =>
    cases w with
    | nil => simp [IsReduced]
    | @cons _ z _ h' w =>
      simp only [IsReduced, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.edges_cons,
        List.isChain_cons_cons] at ih ⊢
      refine and_congr (not_congr ⟨fun e => ?_, fun e => ?_⟩) ih
      · have : z = u := congrArg (fun d : T.Dart => d.snd) e
        rw [this, Sym2.eq_swap]
      · have : z = u := by
          rw [Sym2.eq_swap, Sym2.congr_right] at e
          exact e.symm
        subst this
        rfl

/-- A simple graph is a tree as a graph with oriented edges if and only if it is a tree. -/
theorem isTree_ofSimpleGraph_iff : IsTree (ofSimpleGraph T) ↔ T.IsTree := by
  constructor
  · intro h
    have := h.nonempty
    refine ⟨⟨fun x y => ?_⟩, fun v c hc => ?_⟩
    · obtain ⟨p, hp⟩ := h.exists_isEdgePath x y
      exact ⟨(exists_darts_eq hp).choose⟩
    · have h1 := h.eq_nil (isEdgePath_darts c)
        ((isReduced_darts_iff c).2 hc.edges_nodup.isChain)
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons _ _ => simp at h1
  · intro h
    refine ⟨h.connected.nonempty, fun x y => ?_, fun {x p} hp hr => ?_⟩
    · obtain ⟨w⟩ := h.connected x y
      exact ⟨_, isEdgePath_darts w⟩
    · obtain ⟨w, rfl⟩ := exists_darts_eq hp
      have := (h.isAcyclic.isPath_iff_isChain w).2 ((isReduced_darts_iff w).1 hr)
      exact SimpleGraph.Walk.darts_eq_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 this)

end Published2.Graph
