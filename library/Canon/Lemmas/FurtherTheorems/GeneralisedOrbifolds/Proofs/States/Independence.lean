/-
The pairs of a triangulated bordism do not depend on the triangulation.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Changes
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.BordismPairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.OneFourBalls
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PillowStrands
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedBalls
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeEnds

/-!
# Independence of the triangulation

All triangulations of a bordism that agree at its ends have the same pairs of linear maps. So do all
glued systems of tetrahedra with the same free faces, so the pairs of such a system are pairs of the
class of the bordism.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_eq`: the pairs of two glued systems with the same
  free faces.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_orbifoldSystem_eq`: the pairs of two
  triangulations of one bordism.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_subset_bordismPairs`: the pairs of a glued system
  are pairs of the class of its bordism.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')

include hθ hr hD hθ' hr'

section Surfaces

variable {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- **The pairs of a glued system whose free faces triangulate the ends depend only on these.** -/
theorem strandPairs_eq {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hor : T.IsOriented V.orientation) (hor' : T'.IsOriented V.orientation) (hglue : T.IsGlued)
    (hglue' : T'.IsGlued) (hF : freeFaces T = endFaces V τ τ')
    (hF' : freeFaces T' = endFaces V τ τ') (n : ℤ) :
    strandPairs Z Z' n T = strandPairs Z Z' n T' := by
  have := hθ.1.1
  exact strandPairs_eq_of_freeFaces hθ hr hθ' hr' Z Z' n (hasStrandBall_oneFour D _ _)
    (hasStrandBall_zeroOne _ _ hD) (hasStrandBall_threeFour _ _ hD) (hasStrandPillow hD)
    hor hor' hglue hglue' hF hF'

/-- **The pairs of a triangulated bordism depend only on the triangulations of its ends.** -/
theorem strandPairs_orbifoldSystem_eq (t t' : BordismTriangulation V τ τ') (n : ℤ) :
    strandPairs Z Z' (S := S) (S' := S') (V := V) n (orbifoldSystem t) =
      strandPairs Z Z' (S := S) (S' := S') (V := V) n (orbifoldSystem t') :=
  strandPairs_eq hθ hr hD hθ' hr' Z Z' (isOriented_orbifoldSystem t) (isOriented_orbifoldSystem t')
    (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _)
    (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _) (freeFaces_orbifoldSystem t)
    (freeFaces_orbifoldSystem t') n

end Surfaces

/-- **The pairs of a glued system are pairs of the class of its bordism**, if the free faces are the
triangles of the ends, in the reversed order. -/
theorem strandPairs_subset_bordismPairs {M N : BordismB.ClosedOrientedManifold 2}
    {V : BordismB M N} {a : ColouredSurface D.CrossingObject M}
    {b : ColouredSurface D.CrossingObject N}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hor : T.IsOriented V.orientation) (hglue : T.IsGlued)
    (hF : freeFaces T = endFaces V (reversedEnd a.triangulation) (reversedEnd b.triangulation))
    (n : ℤ) :
    strandPairs (S := a.marked) (S' := b.marked) (V := V) Z Z' n T ⊆
      bordismPairs Z Z' (BordismB.Hom.mk V) a b := fun _ hp =>
  let ⟨t, ht⟩ := exists_bordismTriangulation V a.triangulation b.triangulation
  ⟨V, t, n, rfl, ht, (strandPairs_eq (S := a.marked) (S' := b.marked) hθ hr hD hθ' hr' Z Z' hor
    (isOriented_orbifoldSystem t) hglue (FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _) hF
    (freeFaces_orbifoldSystem t) n).subset hp⟩

end FurtherTheorems.GeneralisedOrbifolds

end
