import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.UniversalPoints
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.BundleMap
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.CoordinateDeformations
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.FieldCoordinates
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.FieldDeformations
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.PairsProduct
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.ShearDeformations

/-!
# The Picard stack after an extension of the ground field

Let `X` be a smooth projective curve over a field `k` of characteristic zero, and `K` an algebraic
closure of `k`.  After a product with the derived stack of the spectrum of `K`, the prestack of maps
from `X` to the stack of lines is the derived stack of the Picard stack.

## Main results

* `LanglandsStatement.isUniversalMapTo_prod_specOver`: stacks with the points of the Picard stack.
* `LanglandsStatement.exists_bundleMap_specOver`: the prestack of maps.
-/

universe u

open CategoryTheory SSet AlgebraicGeometry InfinityCat DerivedGeometry
open DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack ClassicalLanglands LanglandsSpectral

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom] {Z M : Prestack k}

attribute [local instance] DivisionRing.toRatAlgebra

variable {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
  {j : (linePrestack k).toPrestack ⟶ Z} (hj : IsUniversalMapTo IsDerivedStack j.hom)

section

variable (hM : IsDerivedStack M.obj) (hl : IsPostnikovLocal M.obj)
  (hi : ∀ n : ℕ, InjectiveOnShift M.obj (n + 1 : ℕ))
  {β : (picardPrestack X).toPrestack ⟶ M} (hβ : KeepsPoints β)

include hζ hj hM hl hi hβ

/-- **The Picard stack over the closure of the field**: let `M` be a derived stack with the points
of the Picard stack over ordinary algebras.  If it is Postnikov local with connected deformations,
then its product with the derived stack of the closure `K` of the field is the derived stack of the
product of the Picard stack with the spectrum of `K`. -/
theorem isUniversalMapTo_prod_specOver {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic k K] {G : Prestack k}
    {γ : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ G}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom) :
    IsUniversalMapTo IsDerivedStack (prod.lift
      (toPrestackMap (fiberProductFst (picardPrestack X).toFinal
        (schemePrestack (Picard.specOver k K)).toFinal) ≫ β)
      (toPrestackMap (fiberProductSnd (picardPrestack X).toFinal
        (schemePrestack (Picard.specOver k K)).toFinal) ≫ γ)).hom := by
  obtain ⟨W, ψ, _, _, F, η, κ, hη, hκ, h⟩ := exists_fieldCoordinates (K := K) X hj
  have : AlgebraicGeometry.IsSeparated (Picard.specOver k K).hom :=
    inferInstanceAs (AlgebraicGeometry.IsSeparated (Spec.map _))
  exact h.isUniversalMapTo (hβ.prodLift (keepsPoints_schemePrestack hγ)) hκ
    (isDerivedStack_prod hM hγ.2.1)
    (.baseProd F.property Z.property (isPostnikovLocal_schemeStack hη)
      (exists_classifyingData hζ).2.1)
    (.baseProd M.property G.property hl
      (isPostnikovLocal_schemeStack (isUniversalMapTo_toPrestackUnit_comp_iff.2 hγ)))
    (injectiveOnShift_fieldCoordinates X (ψ := ψ) hζ hη hκ)
    fun n => .baseProd (hi n) (injectiveOnShift_specOver hγ n)

/-- **Maps of pairs over the closure of the field**: every derived stack is local along the product
of `Pic × V → M × V` with the derived stack of `K`. -/
theorem isLocalAlong_toPrestackPairs_specOver {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic k K] {G : Prestack k}
    {γ : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ G}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom) (V : ClassicalPrestack k)
    {E : Over (animatedAlgebras k : SSet.{u + 1})} (hE : IsDerivedStack E) :
    IsLocalAlong (prod.map (toPrestackPairs β V) (𝟙 G)).hom E :=
  isLocalAlong_toPrestackPairs_map hγ
    (fun E hE => (isUniversalMapTo_prod_specOver X hζ hj hM hl hi hβ hγ).2.2 E hE.1 hE) V hE

end

include hζ hj in
/-- **Maps from a curve to the stack of lines are line bundles**, after a product with the derived
stack of the closure of the field: there every derived stack is local along the maps of pairs of the
map that the tautological line gives. -/
theorem exists_bundleMap_specOver {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic k K] {G : Prestack k}
    {γ : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ G}
    (hγ : IsUniversalMapTo IsDerivedStack γ.hom) :
    ∃ β : (picardPrestack X).toPrestack ⟶ maps (schemePrestack X).toPrestack Z,
      (∀ (V : ClassicalPrestack k) (E : Over (animatedAlgebras k : SSet.{u + 1})),
        IsDerivedStack E → IsLocalAlong (prod.map (toPrestackPairs β V) (𝟙 G)).hom E) ∧
      AreNaturallyEquivalentOver Z.proj
        (Prestack.Hom.points (toPrestackPairs β (schemePrestack X) ≫
          ObjectProperty.homMk (mappingFibration.eval (schemePrestack X).toPrestack.obj Z.obj)))
        (Prestack.Hom.points ((fibreLine X).classify j)) := by
  have hl := (exists_classifyingData hζ).2.1
  obtain ⟨β, hβ⟩ := DiagramValues.exists_mapOfPairs ((fibreLine X).classify j)
  refine ⟨β, fun V E => isLocalAlong_toPrestackPairs_specOver X hζ hj
    (isDerivedStack_mappingPrestack _ Z hj.2.1) (isPostnikovLocal_maps_curve X hj.2.1 hl)
    (injectiveOnShift_maps_curve X hj.2.1 hl fun n =>
      injectiveOnShift_classifyingStack hζ (Int.natCast_nonneg n))
    (keepsPoints_of_line hj hβ) hγ V, ?_⟩
  exact (congrArg (fun f => AreNaturallyEquivalentOver Z.proj (CommaMorphism.left f)
    ((fibreLine X).classify j).hom.left) (toPrestackPairs_comp_eval β)).mpr hβ

end LanglandsStatement

end
