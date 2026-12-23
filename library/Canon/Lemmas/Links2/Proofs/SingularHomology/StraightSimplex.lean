/-
The straight simplices of the proofs and the official affine simplices.
-/
import Canon.Lemmas.Port.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Published2.SingularHomology.AffineSimplex

/-!
# Straight simplices are affine simplices

The proofs have the straight simplex on given points of a normed space, as a continuous map from the
standard simplex to the space or to a convex subset.  The official affine simplex on these points is
the singular simplex of that map.

## Main results

* `Published2.Links.SingularHomology.ofMap_straightSimplex`: in the space.
* `Published2.Links.SingularHomology.ofMap_straightSimplexIn`: in a convex subset.
* `Published2.Links.SingularHomology.ofMap_portStraightSimplexIn`: the same for the second version
  of the proofs.
-/

namespace Published2.Links.SingularHomology

open Published2.SingularHomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The **straight simplex** of the proofs is the official affine simplex, for all points of a
normed space. -/
theorem ofMap_straightSimplex (v : Fin (n + 1) → E) :
    SingularSimplex.ofMap (Canon.straightSimplex v) = affineSimplex v :=
  rfl

/-- The **straight simplex in a convex set** of the proofs is the official one, for all points of
the set. -/
theorem ofMap_straightSimplexIn {C : Set E} (hC : Convex ℝ C) (v : Fin (n + 1) → C) :
    SingularSimplex.ofMap (Canon.straightSimplexIn hC (fun i => (v i : E)) fun i => (v i).2) =
      affineSimplexIn hC v :=
  rfl

/-- The **straight simplex in a convex set** of the ported proofs is the official one, for all
points of the set. -/
theorem ofMap_portStraightSimplexIn {C : Set E} (hC : Convex ℝ C) (v : Fin (n + 1) → C) :
    SingularSimplex.ofMap (Port.straightSimplexIn hC (fun i => (v i : E)) fun i => (v i).2) =
      affineSimplexIn hC v :=
  rfl

end Published2.Links.SingularHomology
