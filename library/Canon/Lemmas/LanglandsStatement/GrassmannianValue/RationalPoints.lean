import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.GerbeFibre

/-!
# The rational points of the gerbe on the affine Grassmannian

Over each point of the affine Grassmannian at a rational point of the curve the gerbe of square
roots has a rational point, and any two have exactly two morphisms, for a connected reductive group.

## Main results

* `LanglandsStatement.pointsOver_singleton`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)}

/-- **Over each point of the affine Grassmannian the gerbe has one rational point** up to
isomorphism, with two automorphisms. -/
theorem pointsOver_singleton (hH : HopfAlgebra.IsReductive k H) (hA : A.points 0 = x) :
    (pointsOver x {A}).Nonempty ∧
      ∀ a ∈ pointsOver x {A}, ∀ b ∈ pointsOver x {A}, Nat.card (a ⟶ b) = 2 := by
  refine ⟨?_, fun a ⟨ea, ha⟩ b ⟨eb, hb⟩ => ?_⟩
  · obtain ⟨B, e, rfl⟩ := RootedGrassmannianPoint.exists_under_map_eq hH A
    refine ⟨⟨⟨B, LanglandsTheory.Grassmannian.hasBaseChanges_point hH B⟩, fun i => ?_⟩, e, rfl⟩
    obtain ⟨j, rfl⟩ := B.labels.surjective i
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    have h : testHom (𝟙 B.point.chain.algebra) =
        testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ testHom e.hom := by
      rw [← PuncturedDiscData.testHom_comp, ← e.hom_inv_id]
      exact congrArg (fun f => testHom (e.hom ≫ f))
        (CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] _) _ _))
    rw [← hA]
    refine (Category.id_comp _).symm.trans ?_
    rw [← PuncturedDiscData.testHom_id, h, Category.assoc]
    exact congrArg (fun f => testHom _ ≫ testHom e.hom ≫ f)
      (congrFun (AdditionalLemmas.toGrassmannianPoint_points B) 0).symm
  · exact (Nat.card_congr (β := a.obj.obj ⟶ b.obj.obj) ⟨fun f => f.hom.hom, fun f => ⟨⟨f⟩⟩,
      fun _ => rfl, fun _ => rfl⟩).trans
        (RootedGrassmannianPoint.natCard_hom_eq_two hH ea eb (ha.trans hb.symm))

end LanglandsStatement
