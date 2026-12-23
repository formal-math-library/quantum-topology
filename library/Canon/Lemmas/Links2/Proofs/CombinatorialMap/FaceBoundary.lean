/-
The boundary of a face in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.CombinatorialMap.Basic
import Canon.Published.ToricCode.Chain

/-!
# The boundary of a face in the proofs and the official one

Modulo 2, the boundary of a face of a combinatorial map of the proofs is the official one, the star
of the face in the dual map, and the boundary maps from chains of faces to chains of edges agree.
The official map needs a dart. Without darts there are no edges, and the boundary is zero.

## Main statements

* `Published2.Links.CombinatorialMap.faceBoundary_eq_star`: the boundary of a face.
* `Published2.Links.CombinatorialMap.boundary₂_eq_faceBoundary`: the boundary map.
-/

namespace Published2.Links.CombinatorialMap

variable (m : Canon.CombinatorialMap)

/-- The boundary of a face modulo 2 is the star of the face in the official dual map. -/
theorem faceBoundary_eq_star [Nonempty m.Dart] [DecidableEq m.Face] (p : m.Face) :
    m.faceBoundary p = (toMap m).dual.star p := by
  funext e
  rw [CombinatorialMapB.star, Finset.natCast_card_filter, Canon.CombinatorialMap.faceBoundary,
    ← Equiv.sum_comp m.edgeFlip]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [m.edgeOf_edgeFlip]
  congr

/-- The boundary maps modulo 2 from chains of faces to chains of edges are the same. -/
theorem boundary₂_eq_faceBoundary [Nonempty m.Dart] [DecidableEq m.Face] :
    m.boundary₂ = Published.ToricCode.faceBoundary (toMap m) :=
  congrArg (Fintype.linearCombination (ZMod 2)) (funext (faceBoundary_eq_star m))

/-- Without darts there are no edges, and the boundary map of the proofs is zero. -/
theorem boundary₂_eq_zero [IsEmpty m.Dart] : m.boundary₂ = 0 :=
  LinearMap.ext fun _ => funext fun e => e.inductionOn fun d => isEmptyElim (α := m.Dart) d

end Published2.Links.CombinatorialMap
