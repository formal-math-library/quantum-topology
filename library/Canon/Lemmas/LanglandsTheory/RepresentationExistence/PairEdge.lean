import Canon.Lemmas.DerivedGeometry.DG.PairEdgeHomology
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges
import Canon.DerivedGeometry.DG.EdgeMap

/-!
# The edge of a map of pairs at level zero

The map of modules at level zero of the edge of a map of semifree pairs is the extension of the
map of their tuples.  This is the one property of these edges needed for the classes at level
zero; it is proved here without the exponential crystal on the affine line.

## Main results

* `LanglandsTheory.moduleEdgeMap_pairEdge`
-/

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry InfinityCat CommDGAlgCat

namespace LanglandsTheory

/-- At level zero the edge of a map of pairs is the extension of the map of tuples. -/
theorem moduleEdgeMap_pairEdge {k : Type u} [CommRing k] {X Y : SemifreePair k} (f : X ⟶ Y) :
    moduleEdgeMap (SemifreePair.edge f) =
      tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌) := by
  let F := CoherentNerve.down.{u} 1 ⋙
    ComposableArrows.mk₁ ((SemifreePair.toTuples k ⋙ tupleConstantForms k).map f)
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath F
    ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  exact eq_of_heq ((congr_arg_heq moduleEdgeMap (SemifreePair.edge_eq_ofNerve f)).trans
    (heq_of_eq (congrArg (fun g : (show (moduleTuples k).Obj from X.tuple) ⟶
      (show (moduleTuples k).Obj from Y.tuple) => g.1.app (op ⦋0⦌)) h)))

end LanglandsTheory
