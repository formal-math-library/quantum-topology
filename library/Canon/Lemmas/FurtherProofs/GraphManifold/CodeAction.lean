/-
Actions on the line of the groups of trees of pieces.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Real.Basic

/-!
# Actions of the groups of graph manifolds on the line

A foliation of a graph manifold is made from an action of its group on the line.  The pieces only
see the action of their own groups, so the induction along the tree needs no more than these.

## Main definitions

* `GraphManifold.Code.Acts`: actions of the pieces of a tree that fit together.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The group of the boundary torus of the tree acts on the line by `ρ`, and the groups of the
pieces have actions that agree on the tori, for which the fibres of all pairs of pants times the
circle and the cores of all solid tori move the point `x`. -/
def Code.Acts : Code → (Lattice →* (ℝ ≃o ℝ)) → ℝ → Prop
  | .solid, ρ, x => ρ (.ofAdd ![1, 0]) = 1 ∧ ρ (.ofAdd ![0, 1]) x ≠ x
  | .node A s B t, ρ, x => ∃ p : PantsGroup →* (ℝ ≃o ℝ), ρ = p.comp (peripheral 0) ∧
      p (1, .ofAdd 1) x ≠ x ∧ s.Acts ((p.comp (peripheral 1)).comp A.hom) x ∧
        t.Acts ((p.comp (peripheral 2)).comp B.hom) x

end FurtherProofs.GraphManifold
