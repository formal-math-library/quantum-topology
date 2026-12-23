import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe

/-!
# The point of the Grassmannian under a point of the gerbe

The point of the Grassmannian under a point of the gerbe of roots has the points of the curve of the
chain, numbered `0, …, n`, and the modification of the chain, on the disc around this tuple.

## Main results

* `AdditionalLemmas.toGrassmannianPoint_eq`: this form of the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace AdditionalLemmas

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}

/-- The point of the Grassmannian under a point of the gerbe, with the labels `0, …, n`. -/
theorem toGrassmannianPoint_eq (A : RootedGrassmannianPoint k H X n) :
    A.toGrassmannianPoint = ⟨A.point.chain.points ∘ A.labels, A.modification.toClass.pullback
      (functionsTestHom X (A.point.chain.tupleHom (N := A.lastNode) A.labels.range_eq_univ
        (Set.image_empty _)))
      (functionsTestHom X (A.point.chain.tupleHom (N := A.offNode) A.labels.range_eq_univ
        (Set.image_univ.trans A.labels.range_eq_univ)))
      ((ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.point.chain.disjoint
          ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) ≫
            A.point.chain.tupleHom A.labels.range_eq_univ
              (Set.image_univ.trans A.labels.range_eq_univ)) rfl).trans
        (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm)⟩ := by
  first
  | rfl
  | obtain ⟨⟨⟨ρ, R, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩, e, _, _⟩ := A
    obtain rfl : ρ = _ := e
    exact ((GrassmannianPoint.eq_map (𝟙 R) (fun i => by
      rw [PuncturedDiscData.testHom_id, Category.id_comp]; rfl) rfl).trans
        (GrassmannianPoint.map_id _)).symm

/-- The points of the curve of this point are those of the chain. -/
theorem toGrassmannianPoint_points (A : RootedGrassmannianPoint k H X n) :
    A.toGrassmannianPoint.points = A.point.chain.points ∘ A.labels :=
  congrArg GrassmannianPoint.points (toGrassmannianPoint_eq A)

end AdditionalLemmas
