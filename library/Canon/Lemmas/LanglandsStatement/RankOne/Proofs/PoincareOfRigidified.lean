import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DegreeWeightBundle

/-!
# A Poincaré bundle from its rigidified part

A Poincaré bundle is the tensor product of the bundle of the degree, paired with a line bundle `N`
on the local systems, and a multiplicative line bundle whose pullback along the Abel–Jacobi map is
the universal local system divided by `N`.  For `N` the universal local system at a point of the
curve the latter is the part of the local systems rigidified at that point.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsStatement.RankOne.exists_hasPoincareLaws_of_rigidified`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
  ClassicalLanglands

namespace LanglandsStatement.RankOne

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **A Poincaré bundle exists if its rigidified part does**: a multiplicative line bundle `R` on
`LS × Pic_dR` and a line bundle `N` on `LS` with `a^* R ⊗ N` the universal local system. -/
theorem exists_hasPoincareLaws_of_rigidified (ha : HasPointValues a) (hm : HasTensorValues m)
    {N : (QCoh (localSystems X Z) : SSet.{u + 1}) _⦋0⦌} (hN : IsLineBundle _ N)
    {R : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
    (hR : IsLineBundle _ R) (hRm : IsMultiplicativeBundle m R)
    (hRa : pullbackClass (Y := prod (localSystems X Z) (schemeDeRham X))
        (prod.map (𝟙 (localSystems X Z))
          (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass R) *
        pullbackClass (prod.fst (localSystems X Z) (schemeDeRham X)) (sheafClass N) =
      sheafClass (universalBundle L)) :
    ∃ P, HasPoincareLaws L a m P := by
  obtain ⟨D, hD, hDm, hDa⟩ := exists_degreeWeightBundle (S := localSystems X Z) hm hN
  obtain ⟨P, hP⟩ := exists_sheafClass_eq (sheafClass R * sheafClass D)
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hP
  refine ⟨P, hR.of_iso_tensor _ hD i, sheafClass_eq_iff.1 ?_,
    hRm.of_iso_tensor hDm _ i⟩
  rw [← pullbackClass_sheafClass, hP, map_mul]
  refine Eq.trans ?_ hRa
  refine congrArg (_ * ·) ?_
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass]
  exact sheafClass_eq_iff.2 (hDa a ha)

end LanglandsStatement.RankOne

end
