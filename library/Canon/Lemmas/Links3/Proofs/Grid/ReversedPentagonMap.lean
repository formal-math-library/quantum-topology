import Canon.Lemmas.Links3.Proofs.Grid.CommutationMaps

/-!
# Weighted pentagon maps in the opposite direction

A commutation of two neighbouring columns of a grid diagram has a pentagon map in each direction.
For weights `w` of the cells of the grid, `Grid.pentMap'` leads to the complex with the weights `w`
from the one in which the two columns have exchanged their weights.  If the weights count the `O`s,
this is the official pentagon map with the opposite sign.

## Main results

* `Published3.Links.ReversedPentagons.pentagonMap_eq_neg_pentMap'`
-/

open Grid

namespace Published3.Links.ReversedPentagons

variable {n : ℕ} {G : Grid.Diagram n} (c : GridCommutation G) {k : Type*} [CommRing k]

/-- **Pentagon maps in the opposite direction**: let the `i`-th `O` of `G` have the weight `U_i` and
the other cells the weight `1`.  The map `Grid.pentMap'` to the complex in which the two columns
have exchanged these weights is the negative of the official pentagon map before the exchange of the
two variables. -/
theorem pentagonMap_eq_neg_pentMap' (T : SignAssignment n) (v : State n →₀ MvPolynomial (Fin n) k) :
    c.pentagonMap k T v =
      -Finsupp.mapRange (MvPolynomial.rename (Equiv.swap c.left c.right)) (map_zero _)
        (pentMap' T (swapWeight c.left c.right fun p =>
          if p.2 = G.O p.1 then MvPolynomial.X p.1 else 1) c.left c.right c.a v) := by
  rw [pentMap'_eq_neg (CommutationMaps.left_ne_right c), swapWeight_swapWeight, LinearMap.neg_apply,
    Finsupp.mapRange_neg (map_neg _), neg_neg, CommutationMaps.pentagonMap_eq_pentMap]

end Published3.Links.ReversedPentagons
