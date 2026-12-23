/-
Gluing one uni-trivalent graph to legs of another: the proofs and the official gluing.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Lemmas.Jacobi.GlueReach
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Glue
import Canon.Published2.JacobiDiagram.GlueLegs
import Canon.Published2.JacobiDiagram.Strut

/-!
# Gluing one uni-trivalent graph to legs of another

The proofs glue all legs of a graph `E` to legs of a graph `D` with the same names.  They do so
only if no edge of `E` joins two legs, that is, if `E` is strutless.  For such `E` this is the
official gluing along shared legs.

## Main statements

* `Published2.Links.GlueLegs.legsInternal_iff`: the condition is that the graph is strutless.
* `Published2.Links.GlueLegs.toLegged_glueLegs`: the glued graphs are the same.
-/

open Canon.FiniteType Jacobi Jacobi.Diagram Published2.JacobiDiagram

namespace Published2.Links.GlueLegs

variable {V W J L : Type}

/-- All legs of a graph end at trivalent vertices exactly if the graph is strutless. -/
theorem legsInternal_iff (E : Diagram W J) :
    LeggedGraph.LegsInternal E.toLegged ↔ IsStrutless E := by
  refine forall_congr' fun j => ?_
  change (E.pair (Sum.inr j)).isLeft ↔ _
  rcases E.pair (Sum.inr j) with q | k <;> simp

variable [DecidableEq V] [DecidableEq W] [DecidableEq J] [DecidableEq L] [Fintype J] [Fintype L]

/-- Two different half-edges of a glued graph belong to one edge if a chain of edges and glued legs
leads from one to the other. -/
theorem joinLegs_pair_of_reach (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    {x y : HalfEdge V {l : L // m l = l}} (hxy : y ≠ x)
    (h : D.Reach m (glueIncl m x) (glueIncl m y)) : (joinLegs D m hm).pair x = y := by
  have := D.finite_vertices
  refine glueIncl_injective m ?_
  rw [joinLegs, glueIncl_glue_pair]
  exact D.glueEnd_eq_of_reach hm (legMap_glueIncl m x) (legMap_glueIncl m y)
    (fun h => hxy (glueIncl_injective m h)) h

/-- The half-edges of the glued graph, among those of the two graphs that are glued. -/
private def incl (x : HalfEdge (V ⊕ W) L) : HalfEdge (V ⊕ W) ((J ⊕ L) ⊕ (J ⊕ Empty)) :=
  glueIncl (exchangeShared J L Empty) ((legEquiv _ (unsharedEquiv J L Empty)).symm
    ((legEquiv _ (Equiv.sumEmpty L Empty)).symm x))

/-- **Gluing all legs of a strutless graph `E` to legs of `D`** is the official gluing of the two
graphs along their shared legs, where `E` has no further legs. -/
theorem toLegged_glueLegs (D : Diagram V (J ⊕ L)) (E : Diagram W J) (hE : IsStrutless E) :
    ((glueLegs D (E.relabelLegs (Equiv.sumEmpty J Empty).symm)).relabelLegs
        (Equiv.sumEmpty L Empty)).toLegged =
      LeggedGraph.glue D.toLegged E.toLegged ((legsInternal_iff E).2 hE) := by
  set E' := E.relabelLegs (Equiv.sumEmpty J Empty).symm with hE'
  set h := (legsInternal_iff E).2 hE
  have hm := exchangeShared_involutive J L Empty
  let Joined := (disjointUnion D E').Reach (exchangeShared J L Empty)
  -- edges of the two graphs are edges of their union
  have left (y) : Joined (sumEquiv _ _ _ _ (.inl y)) (sumEquiv _ _ _ _ (.inl (D.pair y))) := by
    rw [← sum_pair_inl D E']
    exact reach_pair _ _ _
  have right (z q) (hz : E.pair z = .inl q) :
      Joined (sumEquiv _ _ _ _ (.inr (legEquiv W (Equiv.sumEmpty J Empty).symm z)))
        (.inl (.inr q.1, q.2)) := by
    have := reach_pair (disjointUnion D E') (exchangeShared J L Empty)
      (sumEquiv _ _ _ _ (.inr (legEquiv W (Equiv.sumEmpty J Empty).symm z)))
    rwa [disjointUnion, sum_pair_inr, hE', relabelLegs, map_pair_apply, hz] at this
  -- a chain leads from a half-edge of `D` to its place in the glued graph
  have place (y) : Joined (sumEquiv _ _ _ _ (.inl y))
      (incl (LeggedGraph.gluedOuter E.toLegged h y)) := by
    rcases y with ⟨v, i⟩ | j | l
    · exact Reach.refl _ _ _
    · obtain ⟨q, hq⟩ := Sum.isLeft_iff.1 (h j)
      simp only [LeggedGraph.gluedOuter, hq]
      exact (reach_legMap _ _ _).trans (right (.inr j) q hq)
    · exact Reach.refl _ _ _
  have outer (y) : Joined (incl (LeggedGraph.gluedOuter E.toLegged h y))
      (incl (LeggedGraph.gluedMate D.toLegged E.toLegged h
        (LeggedGraph.gluedOuter E.toLegged h y))) := by
    rw [LeggedGraph.gluedMate_outer]
    exact ((place y).symm hm).trans ((left y).trans (place _))
  refine LeggedGraph.eq_of_mate fun x => ?_
  change ((glueLegs D E').relabelLegs _).pair x = _
  rw [relabelLegs, map_pair, ← Equiv.eq_symm_apply, glueLegs, relabelLegs, map_pair,
    ← Equiv.eq_symm_apply]
  refine joinLegs_pair_of_reach _ hm (fun hx => ?_) ?_
  · exact (LeggedGraph.glue D.toLegged E.toLegged h).mate_ne x
      ((legEquiv _ _).symm.injective ((legEquiv _ _).symm.injective hx))
  · rcases x with ⟨v | w, i⟩ | l
    · exact outer (.inl (v, i))
    · rcases hw : E.toLegged.mate (.inl (w, i)) with q | j
      · simp only [LeggedGraph.glue_mate, LeggedGraph.gluedMate, hw]
        exact right (.inl (w, i)) q hw
      · have := outer (.inr (.inl j))
        rwa [← LeggedGraph.gluedMate_inner E.toLegged h (w, i) j hw] at this
    · exact outer (.inr (.inr l))

end Published2.Links.GlueLegs
