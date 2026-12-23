/-
The numbers of edges of a pointed spoke graph.
-/
import Canon.Published3.PrincipalGraph.Spoke

/-!
# The edges of pointed spoke graphs

## Main result

* `Published3.pointedSpokeGraph_adj`: the number of edges between two vertices.
-/

namespace Published3

/-- The centre of a spoke graph is joined to the first vertex of every arm, and every vertex of an
arm to the next one. -/
theorem pointedSpokeGraph_adj {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (i : ι)
    (v w : Option (Σ j, Fin (a j))) :
    (pointedSpokeGraph a i).adj v w = match v, w with
      | none, none => 0
      | none, some w => if w.2.val = 0 then 1 else 0
      | some v, none => if v.2.val = 0 then 1 else 0
      | some v, some w =>
        if v.1 = w.1 ∧ (v.2.val + 1 = w.2.val ∨ w.2.val + 1 = v.2.val) then 1 else 0 := by
  have h : ((spokeGraph fun j => (a j : ℕ∞)).comap (spokeVertex a)).Adj v w ↔ _ :=
    SpokeGraph.spokeGraph_adj _ (spokeVertex a v) (spokeVertex a w)
  rcases v with - | v <;> rcases w with - | w
  · exact (SimpleGraph.adjMatrix_apply ..).trans (if_neg (SimpleGraph.irrefl _))
  all_goals exact (SimpleGraph.adjMatrix_apply ..).trans (if_congr h rfl rfl)

end Published3
