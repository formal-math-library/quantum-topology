import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.FieldLines
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.FieldMap
import Canon.Lemmas.LanglandsStatement.RankOne.FieldChange.Proofs.Unique
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.Comparison

/-!
# Poincaré bundles are given by the Weil pairing

Let `X` be a smooth projective and geometrically connected curve over a field of characteristic
zero and `Z` the classifying stack of the multiplicative group, so that `Maps(X, Z)` is the stack of
line bundles on `X`.  A sheaf on `Maps(X, Z) × Pic` is a Poincaré bundle exactly when its inverse
image on `Pic × Pic` is the line bundle of the Weil pairing, and there is one such sheaf up to
isomorphism.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.1.

## Main results

* `LanglandsStatement.isPoincareBundle_iff_of_weilLine`: the bundle of the Weil pairing is the one
  Poincaré bundle.
* `LanglandsStatement.exists_isPoincareBundle_iff_weilLine`: **Poincaré bundles are given by the
  Weil pairing**.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet AlgebraicGeometry DerivedGeometry InfinityCat

namespace LanglandsStatement

open ClassicalLanglands ClassicalPrestack DerivedGeometry.Prestack LanglandsSpectral.RankOne
open StackLine (bundleClass)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom] {Z : Prestack k}
  {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The bundle of the Weil pairing is the one Poincaré bundle.**  Let `β : Pic ⟶ Maps(X, Z)` be
the map that takes a line bundle on the curve to its classifying map, and let classes of sheaves on
`Maps(X, Z) × V` be determined by their inverse images on `Pic × V`.  If `P₀` is a line bundle whose
inverse image on `Pic × Pic` is the line `D(E ⊗ M) ⊗ D(E)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` of the Weil pairing,
the Poincaré bundles are the sheaves isomorphic to `P₀`. -/
theorem isPoincareBundle_iff_of_weilLine
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hL : IsGeneratingLineBundle Z L)
    (ha : IsDiagonalMap a) (hm : IsTensorMap m) {j : (linePrestack k).toPrestack ⟶ Z}
    (hj : IsUniversalMapTo IsDerivedStack j.hom)
    {β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z}
    (hβ : ∀ V, Function.Injective (pullbackClass (toPrestackPairs β V)))
    (hβe : AreNaturallyEquivalentOver Z.proj
      (Prestack.Hom.points (toPrestackPairs β (schemePrestack X) ≫
        ObjectProperty.homMk (mappingFibration.eval (schemePrestack X).toPrestack.obj Z.obj)))
      (Prestack.Hom.points ((fibreLine X).classify j)))
    {P₀ : (QCoh (Prestack.prod (maps (schemePrestack X).toPrestack Z)
      (picardPrestack X).toPrestack) : SSet.{u + 1}) _⦋0⦌} (hP₀ : IsLineBundle _ P₀)
    (h₀ : pullbackClass (toPrestackPairs β (picardPrestack X)) (sheafClass P₀) =
      bundleClass j L (weilLine X)) (P) :
    IsPoincareBundle L a m P (.inl rfl) ↔ Nonempty (hoObj P ≅ hoObj P₀) := by
  have hβL : pullbackClass (toPrestackPairs β (schemePrestack X))
      (sheafClass (tautologicalLineBundle L (schemePrestack X).toPrestack)) =
        bundleClass j L (fibreLine X) := by
    rw [tautologicalLineBundle, ← pullbackClass_sheafClass, pullbackClass_pullbackClass,
      pullbackClass_eq_of_areNaturallyEquivalentOver hβe]
    rfl
  obtain ⟨h₁, h₂⟩ := laws_of_pullbackClass_eq_weilLine hj hβ hL.1 hβL ha hm h₀
  rw [isPoincareBundle_iff_sheafClass (.inl rfl) hη hL ha hm, ← sheafClass_eq_iff]
  refine ⟨fun ⟨hP, h₁', h₂'⟩ =>
    sheafClass_eq_of_laws_of_injective (hβ _) hP hP₀ ha hm (h₁'.trans h₁.symm) h₂' h₂, fun e => ?_⟩
  rw [e]
  exact ⟨hP₀.of_iso (sheafClass_eq_iff.1 e).some, h₁, h₂⟩

/-- **Poincaré bundles are given by the Weil pairing**, over any field of characteristic zero.  Let
`Z` be the classifying stack of the multiplicative group, `j` the map from lines to `Z` that takes
free lines to trivial torsors, and `β : Pic ⟶ Maps(X, Z)` the map that takes a line bundle on the
curve to its classifying map; the conditions below determine both up to equivalence.  There is a
sheaf `P₀` such that for each sheaf `P` on `Maps(X, Z) × Pic` the following are equivalent:

* `P` is a Poincaré bundle;
* the inverse image of `P` on `Pic × Pic` is the line `D(E ⊗ M) ⊗ D(E)⁻¹ ⊗ D(M)⁻¹ ⊗ D(O)` of the
  Weil pairing of `E` and `M`, where `D` is the determinant of cohomology;
* `P` is isomorphic to `P₀`.

In particular `P₀` is itself a Poincaré bundle, so there is one, up to isomorphism. -/
theorem exists_isPoincareBundle_iff_weilLine
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η) (hL : IsGeneratingLineBundle Z L)
    (ha : IsDiagonalMap a) (hm : IsTensorMap m) :
    ∃ (j : (linePrestack k).toPrestack ⟶ Z)
      (β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z)
      (P₀ : (QCoh (Prestack.prod (maps (schemePrestack X).toPrestack Z)
        (picardPrestack X).toPrestack) : SSet.{u + 1}) _⦋0⦌),
      IsUniversalMapTo IsDerivedStack j.hom ∧
      AreNaturallyEquivalentOver Z.obj.hom (animatedPointsMap (classifyingToLines k) ≫
        (linePrestack k).toPrestackUnit ≫ j.hom).left η.left ∧
      AreNaturallyEquivalentOver Z.proj
        (Prestack.Hom.points (toPrestackPairs β (schemePrestack X) ≫
          ObjectProperty.homMk (mappingFibration.eval (schemePrestack X).toPrestack.obj Z.obj)))
        (Prestack.Hom.points ((fibreLine X).classify j)) ∧
      ∀ P, [IsPoincareBundle L a m P (.inl rfl),
        Nonempty (hoObj ((underlyingPullback (toPrestackPairs β (picardPrestack X))).app _ P) ≅
          hoObj ((underlyingPullback ((weilLine X).classify j)).app _ L)),
        Nonempty (hoObj P ≅ hoObj P₀)].TFAE := by
  obtain ⟨j, hj, hjη⟩ := exists_linesMap hη
  obtain ⟨G, γ, hγ⟩ := exists_isUniversalMapTo_isDerivedStack
    (schemePrestack (Picard.specOver k (AlgebraicClosure k))).toPrestack.obj
  let g : (schemePrestack (Picard.specOver k (AlgebraicClosure k))).toPrestack ⟶
    (⟨G, hγ.1⟩ : Prestack k) := ObjectProperty.homMk γ
  obtain ⟨β, hβ, hβe⟩ := exists_bundleMap_specOver X hη hj (γ := g) hγ
  have hi (V : ClassicalPrestack k) : Function.Injective (pullbackClass (toPrestackPairs β V)) :=
    (bijective_pullbackClass_of_prod_spec g (hβ V)).1
  obtain ⟨P₀, hP₀, h₀⟩ := exists_isLineBundle_of_prod_spec g hγ.2.1 _ (hβ (picardPrestack X))
    (hL.1.pullback ((weilLine X).classify j))
  have hc := pullbackClass_sheafClass ((weilLine X).classify j) L
  refine ⟨j, β, P₀, hj, hjη, hβe, fun P => ?_⟩
  tfae_have 1 ↔ 3 :=
    isPoincareBundle_iff_of_weilLine hη hL ha hm hj hi hβe hP₀ (h₀.trans hc.symm) P
  tfae_have 2 ↔ 3 := by
    rw [← sheafClass_eq_iff (x := P), ← (hi (picardPrestack X)).eq_iff, h₀,
      pullbackClass_sheafClass]
    exact sheafClass_eq_iff.symm
  tfae_finish

end LanglandsStatement

end
