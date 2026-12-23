import Canon.Lemmas.StateSum.Graded.FaceSum
import Canon.Published.StateSum.LocalWeights

/-!
# State sums with weights of the triangles

In the state sum `Published.StateSum.stateSum` of an ordered simplicial complex the triangles with
different labels may have different sets of states, and every simplex has a weight of its own. The
state sum `StateSum.faceSum` has one set of states for all triangles, no weights of the vertices and
two weights for the tetrahedra, which are told apart by their orderings. It is the first state sum
for these data.
-/

namespace Published.Links.FaceSum

open PreAbstractSimplicialComplex

variable {k J I₀ V : Type*} [Field k] [LT V] [DecidableEq V]

open Classical in
/-- **`StateSum.faceSum` agrees with `Published.StateSum.stateSum`.** It is the state sum in which
every triangle has the states `I₀`, a vertex has the weight `1`, an edge and a triangle have the
weights `de` and `β` at their vertices, and a tetrahedron has the weight `gp` if its ordering
belongs to `P` and the weight `gn` otherwise. -/
theorem faceSum_eq_stateSum (gp gn : _root_.StateSum.TetWeights k J I₀) (de : V → V → J → k)
    (β : _root_.StateSum.FaceWeights k J I₀ V) (K : PreAbstractSimplicialComplex V) [K.IsOrdered]
    (P : Set (Fin 4 → V)) :
    _root_.StateSum.faceSum gp gn de β K P =
      StateSum.stateSum (S := fun _ _ _ => I₀) K (fun _ => 1) (fun e => de e.1.1 e.1.2)
        (fun t => β t.1.1 t.1.2.1 t.1.2.2) fun σ e01 e02 e03 e12 e13 e23 =>
          (if σ.toFun ∈ P then gp else gn) e01 e02 e12 e23 e13 e03 := by
  simp only [_root_.StateSum.faceSum, StateSum.stateSum, finprod_one, one_mul]
  refine finsum_congr fun ℓ => ?_
  rw [mul_comm]
  refine congrArg _ (finsum_congr fun s => ?_)
  rw [mul_comm]
  rfl

end Published.Links.FaceSum
