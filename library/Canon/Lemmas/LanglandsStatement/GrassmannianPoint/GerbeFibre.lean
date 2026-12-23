import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.GerbeMaps

/-!
# The fibres of the gerbe of roots over the Grassmannian

For a connected reductive group on a smooth projective curve two points of the gerbe over one point
of the Grassmannian have exactly two morphisms, over a local algebra in which every unit is a
square, so over the field.

## Main results

* `LanglandsStatement.RootedGrassmannianPoint.natCard_hom_of_map_eq`
* `LanglandsStatement.RootedGrassmannianPoint.exists_under_map_eq` and `natCard_hom_eq_two`: the
  rational points of the affine Grassmannian.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.RootedGrassmannianPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

include hH

/-- **Two points of the gerbe over one point of the Grassmannian** have exactly two morphisms. -/
theorem natCard_hom_of_map_eq {A B : RootedGrassmannianPoint k H X n} {R : CommAlgCat.{u} k}
    [IsLocalRing R] (hR : ∀ c : R, IsUnit c → IsSquare c) (eA : A.point.chain.algebra ≅ R)
    (eB : B.point.chain.algebra ≅ R)
    (h : A.toGrassmannianPoint.map eA.hom = B.toGrassmannianPoint.map eB.hom) :
    Nat.card {φ : A ⟶ B // φ.hom.chain.map = eA.hom ≫ eB.inv} = 2 := by
  have := (CommAlgCat.algEquivOfIso eA).symm.toRingEquiv.isLocalRing
  have := (CommAlgCat.algEquivOfIso eB).symm.toRingEquiv.isLocalRing
  let e := CommAlgCat.algEquivOfIso eB
  refine natCard_hom_over hH (fun c hc => ?_) ?_
  · exact e.symm_apply_apply c ▸ (hR (e c) (hc.map e)).map e.symm
  · rw [← GrassmannianPoint.map_map, h, GrassmannianPoint.map_map, eB.hom_inv_id,
      GrassmannianPoint.map_id]

/-- **Over every rational point of the affine Grassmannian** there is a point of the gerbe. -/
theorem exists_under_map_eq (B : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)) :
    ∃ (A : RootedGrassmannianPoint k H X 0) (e : A.point.chain.algebra ≅ CommAlgCat.of k k),
      A.toGrassmannianPoint.map e.hom = B :=
  exists_toGrassmannianPoint hH B

/-- Two points over one rational point have exactly two morphisms. -/
theorem natCard_hom_eq_two {A B : RootedGrassmannianPoint k H X 0}
    (eA : A.point.chain.algebra ≅ CommAlgCat.of k k)
    (eB : B.point.chain.algebra ≅ CommAlgCat.of k k)
    (h : A.toGrassmannianPoint.map eA.hom = B.toGrassmannianPoint.map eB.hom) :
    Nat.card (Hom A B) = 2 := by
  have hf (φ : A ⟶ B) : φ.hom.chain.map = eA.hom ≫ eB.inv :=
    (cancel_epi eA.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  have hk (c : k) : IsSquare c := IsAlgClosed.exists_eq_mul_self c
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hf).symm).trans
    (natCard_hom_of_map_eq hH (fun c _ => hk c) eA eB h)

end LanglandsStatement.RootedGrassmannianPoint
