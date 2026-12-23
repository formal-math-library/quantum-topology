import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Published2.Grid.Generators

/-!
# Grid states as points of the symmetric product

The proofs have their own bijection of the grid states with the common points of the two tori of the
grid circles in the symmetric product of the torus. It is the official one.

## Main statements

* `Published2.Links.Grid.stateGenerator_eq`
-/

namespace Published2.Links.Grid

/-- **Grid states as points of the symmetric product.** For every grid diagram of positive grid
number `n`, the proofs' bijection of the grid states with `T_α ∩ T_β` is the official bijection with
the generators of the Heegaard diagram. -/
theorem stateGenerator_eq {n : ℕ} [NeZero n] (G : Grid.Diagram n) :
    ToroidalGrid.stateGenerator G = FloerAnalysis.Grid.gridGenerators n :=
  Equiv.ext fun _ => rfl

end Published2.Links.Grid
