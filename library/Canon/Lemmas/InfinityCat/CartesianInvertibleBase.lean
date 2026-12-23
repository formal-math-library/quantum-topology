import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Cartesian edges over invertible edges are invertible

## Main results

* `InfinityCat.IsCartesianEdge.isInvertibleEdge_of_base`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S} [Quasicategory S]

/-- A Cartesian edge of an inner fibration over an invertible edge of a quasicategory is
invertible. -/
theorem IsCartesianEdge.isInvertibleEdge_of_base (hq : InnerFibration q) {x y : X _⦋0⦌}
    (e : Edge x y) (he : SSet.IsCartesianEdge q e.edge)
    (hb : S.IsInvertibleEdge (q.app _ e.edge)) : X.IsInvertibleEdge e.edge := by
  have := hq
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have : Quasicategory X := quasicategory_of_innerFibration q
  have : Quasicategory X.op := quasicategory_of_innerFibration (opFunctor.map q)
  rw [← isInvertibleEdge_iff_edge, ← isInvertibleEdge_opEdge_iff, isInvertibleEdge_iff_edge]
  refine IsCoCartesianEdge.isInvertibleEdge_of_base (SSet.JoyalHorn.innerFibration_op (F := q))
    (opEdge e) ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 he) ?_
  exact (isInvertibleEdge_iff_edge (opEdge (e.map q))).1
    ((isInvertibleEdge_opEdge_iff (e.map q)).2 ((isInvertibleEdge_iff_edge (e.map q)).2 hb))

end InfinityCat
