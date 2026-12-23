/-
The pairs of linear maps of coloured triangulated bordisms.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Sums.Proofs.GluedSystems

/-!
# The pairs of coloured triangulated bordisms

A closed surface with a Lagrangian, a triangulation and colours in `C_A` at the triangles has a
space in every theory `Z'` of `C_A`, and, with lines with strands at the triangles, one in every
theory `Z` of `C`.  A class of bordisms between such surfaces has pairs of maps between these
spaces, one for each triangulation of a bordism of the class and each choice of colours inside.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.LagrangianTriangulation M`,
  `FurtherTheorems.GeneralisedOrbifolds.ColouredSurface X M`: the data on a surface.
* `FurtherTheorems.GeneralisedOrbifolds.bordismPairs Z Z' f a b`: the pairs of a class of bordisms.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A Lagrangian and a triangulation of a closed surface. -/
structure LagrangianTriangulation (M : BordismB.ClosedOrientedManifold 2) : Type u where
  /-- The Lagrangian. -/
  lagrangian : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ M.carrier ℝ 1)
  isLagrangian : M.IsLagrangianB lagrangian
  /-- The triangulation. -/
  triangulation : OrderedTriangulation M

/-- The surface with the Lagrangian. -/
abbrev LagrangianTriangulation.surface {M : BordismB.ClosedOrientedManifold 2}
    (τ : LagrangianTriangulation.{u} M) : BordismB.ExtendedSurface :=
  ⟨M, τ.lagrangian, τ.isLagrangian⟩

/-- A closed surface with a Lagrangian and a triangulation whose triangles have colours in `X`. -/
structure ColouredSurface (X : Type u) (M : BordismB.ClosedOrientedManifold 2) : Type u extends
    LagrangianTriangulation.{u} M where
  /-- The colours of the triangles. -/
  colour : triangulation.toTriangulation.Simplex 2 → X

/-- The surface with a marked point of its colour at the barycentre of every triangle. -/
abbrev ColouredSurface.marked {X : Type u} {M : BordismB.ClosedOrientedManifold 2}
    (a : ColouredSurface X M) : DecoratedSurface X :=
  halfMarked a.surface a.triangulation a.colour

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

/-- **The pairs of a class of bordisms**: those of the triangulations of its bordisms, for all
weights. -/
def bordismPairs (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
    {M N : BordismB.ClosedOrientedManifold 2} (f : M ⟶ N) (a : ColouredSurface D.CrossingObject M)
    (b : ColouredSurface D.CrossingObject N) :
    Set ((Z.obj (strandSurface D a.marked) ⟶ Z.obj (strandSurface D b.marked)) ×
      (Z'.obj a.marked ⟶ Z'.obj b.marked)) :=
  {p | ∃ (V : BordismB M N) (t : BordismTriangulation V a.triangulation b.triangulation) (n : ℤ),
    BordismB.Hom.mk V = f ∧ t.IsFull ∧
      p ∈ strandPairs (S := a.marked) (S' := b.marked) (V := V) Z Z' n (orbifoldSystem t)}

end FurtherTheorems.GeneralisedOrbifolds

end
