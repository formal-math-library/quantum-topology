import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AlgebraicClosure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.CartesianCharts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.DualTransfer
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SheafMapsIso
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StrataSupport

/-!
# Duals and smooth inverse images

A smooth map `φ : S ⟶ T` of quotient stacks keeps the étale schemes over charts. So the sheaves
`Ext^j(K, L)` of complexes on `T` commute with the inverse image for `φ`, if the cohomology sheaves
of `K` are compatible with inverse images.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_sheafMaps_inverseImage_iso`: the sheaves of maps between
  complexes.
* `FurtherNotions.WebsterWilliamson.nonempty_dualHomology_inverseImage_iso`: the duals.
-/

open CategoryTheory Limits Opposite DerivedCategory WebsterWilliamson QuotientStack
  QuotientStack.Chart Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

namespace ClosedParts

variable {v : Chart S F ⥤ Chart T F} (hv : ClosedParts v)
  (hi : ∀ q, Function.Injective (hv.functions q)) {R : Type} [CommRing R]

include hv hi in
theorem isGeneratedBy_comp [v.IsCocontinuous (etaleTopology S F) (etaleTopology T F)]
    {W : Chart S F} {P : (Chart T F)ᵒᵖ ⥤ ModuleCat.{0} R}
    (h : IsGeneratedBy ((etaleTopology T F).over (v.obj W)) (smallCharts W ⋙ Over.post v)
      ((Over.forget (v.obj W)).op ⋙ P)) :
    IsGeneratedBy ((etaleTopology S F).over W) (smallCharts W) ((Over.forget W).op ⋙ v.op ⋙ P) :=
  h.functor_comp (hv.bijective_post_map hi W)

variable [v.IsContinuous (etaleTopology S F) (etaleTopology T F)]

instance (W : Chart S F) : ((smallCharts W ⋙ Over.post v) ⋙ Over.forget (v.obj W)).IsContinuous
    (smallTopology W) (etaleTopology T F) :=
  Functor.isContinuous_comp (smallCharts W ⋙ Over.forget W) v _ (etaleTopology S F) _

variable [v.IsCocontinuous (etaleTopology S F) (etaleTopology T F)]
  [HasDerivedCategory (WeilSheaf S F R)] [HasDerivedCategory (WeilSheaf T F R)]
  {M : Plus (WeilSheaf T F R)}
  (hM : ∀ n l, IsCartesian T F R (levelSheaf ((Plus.homologyFunctor _ n).obj M) l))

include hv hi hM in
theorem bijective_restrictedSquare (W : Chart S F) (L : Plus (WeilSheaf T F R)) : Function.Bijective
    fun f : ((extendedRestriction (etaleTopology T F) R).obj (v.obj W)).mapDerivedPlus.obj M ⟶ L ↦
      (exchangeMap (restrictedSquare R v (etaleTopology S F) (etaleTopology T F) W)).app M ≫
        (sitePullback R v (etaleTopology S F) (etaleTopology T F)).mapDerivedPlus.map f := by
  have := hv.representablyFlat W
  have h₁ (n) : IsGeneratedBy ((etaleTopology T F).over (v.obj W)) (smallCharts W ⋙ Over.post v)
      ((Over.forget (v.obj W)).op ⋙ ((Plus.homologyFunctor _ n).obj M).obj) :=
    isGeneratedBy_smallCharts_comp v (fun p r g hg ↦ hv.exists_iso g
      (RingHom.Etale.stableUnderComposition _ _ (.of_bijective ⟨hi p, hv.surjective p⟩) hg))
      (fun _ _ f ↦ isGeneratedAlong_of_isCartesian (hM n) f) W
  have : HasDerivedCategory (Sheaf (smallTopology W) (ModuleCat.{0} R)) := .standard _
  exact FurtherNotions.WebsterWilliamson.bijective_restrictedSquare (smallTopology W) (smallCharts W) h₁
    (fun n ↦ hv.isGeneratedBy_comp hi (h₁ n)) L

end ClosedParts

variable {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R]

/-- A smooth map of quotient stacks keeps the functions of charts. -/
def closedPartsChartMap : ClosedParts (chartMap (F := F) hφ) where
  functions q := RingHom.id q.ring
  surjective _ := Function.surjective_id
  map_functions _ _ := rfl
  ker_le _ := ((RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id).trans_le bot_le
  level_obj _ := rfl

/-- The sheaves of maps between complexes commute with the inverse image for a smooth map, if the
cohomology sheaves of the first complex are compatible with inverse images. -/
theorem nonempty_sheafMaps_inverseImage_iso [HasDerivedCategory (WeilSheaf S F R)]
    [HasDerivedCategory (WeilSheaf T F R)] {B : Type*} [Category* B]
    (G : B ⥤ Plus (WeilSheaf T F R))
    (hG : ∀ b n l, IsCartesian T F R (levelSheaf ((Plus.homologyFunctor _ n).obj (G.obj b)) l))
    (L : Plus (WeilSheaf T F R)) :
    Nonempty (G.op ⋙ (sheafMaps (etaleTopology T F) R).obj L ⋙ inverseImage hφ R ≅
      (G ⋙ (inverseImage hφ R).mapDerivedPlus).op ⋙
        (sheafMaps (etaleTopology S F) R).obj ((inverseImage hφ R).mapDerivedPlus.obj L)) :=
  nonempty_sheafMaps_iso G fun K W ↦
    (closedPartsChartMap hφ).bijective_restrictedSquare (fun _ ↦ Function.injective_id) (hG K) W L

end

section

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R]

/-- The cohomology sheaves on the charts of a complex of Weil sheaves. -/
theorem isCartesian_homologyFunctor {K : Plus (WeilSystem T F R)}
    (hK : cohomologyProperty (cartesianSystem T F R) K) (n : ℤ) (l : ℕ) :
    IsCartesian T F R (levelSheaf
      ((Plus.homologyFunctor _ n).obj ((toSystem T F R).inv.mapDerivedPlus.obj K)) l) :=
  (IsCartesian T F R).prop_of_iso ((member (op l)).mapIso ((toSystem T F R).mapIso
    (((toSystem T F R).inv.mapDerivedPlusHomologyIso n).app K) ≪≫
      (toSystem T F R).asEquivalence.counitIso.app _)).symm (hK n (op l))

variable {φ : Map S T} (hφ : φ.IsSmooth)

/-- **Duals commute with smooth inverse images.** The dual of a complex `K` commutes with the
inverse image for a smooth map, naturally in `K`, if the cohomology sheaves of `K` are compatible
with inverse images. -/
theorem nonempty_dualHomology_inverseImage_iso {B : Type*} [Category* B]
    (G : B ⥤ Plus (WeilSystem T F R))
    (hG : ∀ b, cohomologyProperty (cartesianSystem T F R) (G.obj b)) (ℓ : ℕ) (j : ℤ) :
    Nonempty (G.op ⋙ Weil.dualHomology T F R ℓ j ⋙ Weil.inverseImage F hφ R ≅
      (G ⋙ (Weil.inverseImage F hφ R).mapDerivedPlus).op ⋙ Weil.dualHomology S F R ℓ j) :=
  nonempty_dualHomology_iso hφ G j fun L ↦ nonempty_sheafMaps_inverseImage_iso hφ
    (G ⋙ (toSystem T F R).inv.mapDerivedPlus) (fun b ↦ isCartesian_homologyFunctor (hG b)) L

end

end FurtherNotions.WebsterWilliamson
