import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# Positions of points of the gerbe on the Grassmannian

## Main definitions

* `LanglandsStatement.RootedGrassmannianPoint.HasPosition`: the position of the point of the
  Grassmannian under a rational point of the gerbe.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace LanglandsStatement.RootedGrassmannianPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A rational point of the gerbe lies over a point of the Grassmannian of relative position `l`. -/
def HasPosition (A : RootedGrassmannianPoint k H X 0) (P : HopfAlgebra.BorelTorus k H Λ)
    (l : Λ →+ ℤ) : Prop :=
  ∃ e : A.point.chain.algebra ≅ CommAlgCat.of k k,
    (A.toGrassmannianPoint.map e.hom :
      GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)).HasPosition (𝟙 _) P l

end LanglandsStatement.RootedGrassmannianPoint
