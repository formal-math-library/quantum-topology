import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures

/-!
# Sheaves on tuples with one module for each algebra

A section of the family of modules over the algebras gives a sheaf on the tuples over each vertex
of the operators.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat AlgebraicGeometry

namespace LanglandsStatement.TupleSheafFixtures

open GrassmannianValueFixtures

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- The sheaf on tuples of a section, over a vertex of the operators. -/
def tupleObject (s : AlgebraSection k) (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    (sheafFamily ((operationTuples X).hom ≫ fst _ _) (operationTuples.toAlgebras X)) _⦋0⦌ :=
  ⟨σ, pullback.snd _ _ ≫ pullback.snd _ _ ≫ s.map, by
    refine ⟨?_, fun e _ => ?_⟩
    · rw [moduleFamilyProj, comp_lift, Category.assoc, Category.assoc, s.toAlgebra,
        Category.assoc, Category.assoc, s.toNFin, Category.comp_id, partPoints.base]
      refine congrArg (lift _) ?_
      rw [SSet.comp_const, SSet.comp_const, toFinPtd_vertex]
      ext d x
      rfl
    · simp only [NatTrans.comp_app_apply]
      exact s.coCartesian _⟩

end LanglandsStatement.TupleSheafFixtures

end
