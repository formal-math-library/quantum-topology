import Canon.LanglandsStatement.RankOne.Poincare
import Canon.Lemmas.ClassicalLanglands.WeilPairing.DiagonalLine
import Canon.Lemmas.ClassicalLanglands.WeilPairing.LineTensor
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Proofs.ConstantTensor
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.LinesTensor
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses

/-!
# The bundle of the Weil pairing satisfies the laws of a Poincaré bundle

Let `Z` be the classifying stack of the multiplicative group and `β : Pic ⟶ Maps(X, Z)` the map
that gives a line bundle on a curve `X` its classifying map.  The Weil pairing is a map from
`Maps(X, Z) × Pic` to `Z`.  Its line bundle restricts to the tautological one along the Abel–Jacobi
map and respects tensor products in the second component, so it is a Poincaré bundle.

## Main results

* `LanglandsStatement.isPoincareBundle_iff_sheafClass`: the laws, for classes of sheaves.
* `LanglandsStatement.laws_of_pullbackClass_eq_weilLine`: the laws of the Weil pairing.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat Opposite

namespace LanglandsStatement

open ClassicalLanglands ClassicalPrestack DerivedGeometry.Prestack LanglandsSpectral.RankOne
open StackLine (bundleClass bundleClass_congr pullbackClass_pairs_prodMap)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

attribute [local instance] DivisionRing.toRatAlgebra

/-- The laws of a Poincaré bundle, for classes of sheaves. -/
theorem isPoincareBundle_iff_sheafClass {D : ClassicalPrestack k → Prestack k}
    (t : D = ClassicalPrestack.toPrestack ⊕' D = ClassicalPrestack.deRham)
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hL : IsGeneratingLineBundle Z L)
    (ha : IsDiagonalMap a) (hm : IsTensorMap m)
    (P : (QCoh (Prestack.prod (maps (D (schemePrestack X)) Z) (D (picardPrestack X))) :
      SSet.{u + 1}) _⦋0⦌) :
    IsPoincareBundle L a m P t ↔ IsLineBundle _ P ∧
      pullbackClass (Prestack.prod.map (𝟙 _) (mapUnder t a)) (sheafClass P) =
        sheafClass (tautologicalLineBundle L (D (schemePrestack X))) ∧
      pullbackClass (Prestack.prod.map (𝟙 _) (mapUnder t m)) (sheafClass P) =
        pullbackClass (Prestack.prod.map (𝟙 _) (mapUnder t (picardSquareFst X))) (sheafClass P) *
        pullbackClass (Prestack.prod.map (𝟙 _) (mapUnder t (picardSquareSnd X)))
          (sheafClass P) := by
  rw [pullbackClass_sheafClass, pullbackClass_sheafClass, pullbackClass_sheafClass,
    pullbackClass_sheafClass, sheafClass_eq_iff, ← SatakeTheory.isTensorOf_pair_iff_sheafClass]
  exact ⟨fun h => ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩, fun h => ⟨⟨ℤ, inferInstance, inferInstance,
    inferInstance, η, hη⟩, hL, ha, hm, h⟩⟩

variable [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

/-- **The laws of the Weil pairing**: a class on `Maps(X, Z) × Pic` whose inverse image on
`Pic × Pic` is that of the Weil line has the laws of a Poincaré bundle. -/
theorem laws_of_pullbackClass_eq_weilLine {j : (linePrestack k).toPrestack ⟶ Z}
    (hj : IsUniversalMapTo IsDerivedStack j.hom)
    {β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z}
    (hβ : ∀ V, Function.Injective (pullbackClass (toPrestackPairs β V))) (hL : IsLineBundle Z L)
    (hβL : pullbackClass (toPrestackPairs β (schemePrestack X))
      (sheafClass (tautologicalLineBundle L (schemePrestack X).toPrestack)) =
        bundleClass j L (fibreLine X))
    (ha : IsDiagonalMap a) (hm : IsTensorMap m) {c : SheafClasses (Prestack.prod
      (maps (schemePrestack X).toPrestack Z) (picardPrestack X).toPrestack)}
    (hc : pullbackClass (toPrestackPairs β (picardPrestack X)) c = bundleClass j L (weilLine X)) :
    pullbackClass (Prestack.prod.map (𝟙 _) (toPrestackMap a)) c =
        sheafClass (tautologicalLineBundle L (schemePrestack X).toPrestack) ∧
      pullbackClass (Prestack.prod.map (𝟙 _) (toPrestackMap m)) c =
        pullbackClass (Prestack.prod.map (𝟙 _) (toPrestackMap (picardSquareFst X))) c *
        pullbackClass (Prestack.prod.map (𝟙 _) (toPrestackMap (picardSquareSnd X))) c := by
  refine ⟨hβ _ ?_, hβ _ ?_⟩
  · obtain ⟨e⟩ := nonempty_weilLine_diagonal_iso ha
    rw [pullbackClass_pairs_prodMap hc, hβL]
    exact bundleClass_congr e
  · obtain ⟨e⟩ := nonempty_weilLine_tensor X hm
    rw [map_mul, pullbackClass_pairs_prodMap hc, pullbackClass_pairs_prodMap hc,
      pullbackClass_pairs_prodMap hc, bundleClass_congr e]
    exact pullbackClass_classify_tensor hj _ _ hL

end LanglandsStatement

end
