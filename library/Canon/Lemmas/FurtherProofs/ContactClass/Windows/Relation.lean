/-
Moves that carry the classes on the generators with points in given sets.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex
import Canon.StatementNotions.StepMap

/-!
# Classes on the generators with points in given sets

Given sets in a based manifold single out generators of every diagram: those with a point in each
of the sets.  A vertex leads to another one along the sets when a move between them carries the
classes on these generators to such classes.

## Main definitions

* `FurtherProofs.ContactClass.meeting D W`: the generators with a point in each of the sets.
* `FurtherProofs.ContactClass.LeadsAlong W n n'`: a move from `n` to `n'` carries the classes.
-/

open FloerAnalysis HeegaardFloer StatementNotions
open scoped Manifold ContDiff Polynomial

namespace FurtherProofs.ContactClass

variable {κ : Type*}

/-- The generators of the diagram `D` with a point in each of the sets `W j`. -/
def meeting {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (W : κ → Set M) : Set D.Generator :=
  {x | ∀ j, ∃ p ∈ SymmetricProductSpace.points x.1, D.inclusion p ∈ W j}

/-- The isomorphism of a move from `n` to `n'` carries the classes on the generators with a point in
each of the sets `W j` to such classes. -/
def LeadsAlong {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (W : κ → Set X.carrier)
    (n n' : FloerVertex X f s) : Prop :=
  ∃ m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, IsStepMap n n' m.toLinearMap ∧
    ∀ h, IsVertexClassOn n (meeting n.diagram W) h →
      IsVertexClassOn n' (meeting n'.diagram W) (m h)

end FurtherProofs.ContactClass
