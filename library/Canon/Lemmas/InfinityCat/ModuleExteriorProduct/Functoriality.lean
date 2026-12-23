import Canon.Lemmas.InfinityCat.BilinearDomain.CoCartesian
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Existence

/-!
# External tensor products are functorial

A symmetric monoidal functor takes external tensor products to external tensor products, and they
can be taken along one to the first module.

## Main results

* `InfinityCat.IsExternalTensorProduct.comp_map`
* `InfinityCat.IsExternalTensorProduct.mapFst_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section Edges

variable {V V' M M' K : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {s' : M' ⟶ NMarked.{u} Unit} {r' : M' ⟶ V'} {F G : K ⟶ M}
  {φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (NMarked.{u} Unit)}
  {e : K ⟶ (ihom (Δ[1] : SSet.{u})).obj V}

/-- Linear functors keep natural coCartesian edges. -/
theorem HasCoCartesianEdges.map (hFG : HasCoCartesianEdges s r F G φ e) {h : M ⟶ M'} {t : V ⟶ V'}
    (hs : h ≫ s' = s) (hr : h ≫ r' = r ≫ t)
    (hc : ∀ x : M _⦋1⦌, IsCoCartesianEdge s x → IsCoCartesianEdge s' (h.app _ x)) :
    HasCoCartesianEdges s' r' (F ≫ h) (G ≫ h) φ (e ≫ (ihom (Δ[1] : SSet.{u})).map t) := by
  obtain ⟨ε, hε, rfl, rfl, rfl, rfl⟩ := hFG
  refine ⟨ε ≫ (ihom (Δ[1] : SSet.{u})).map h, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · rw [NatTrans.comp_app_apply, ihomEdge_ihomMap]
    exact hc _ (hε x)
  · rw [Category.assoc, map_arrowEnd, Category.assoc]
  · rw [Category.assoc, map_arrowEnd, Category.assoc]
  · rw [Category.assoc, ← Functor.map_comp, hs]
  · rw [Category.assoc, ← Functor.map_comp, hr, Functor.map_comp, Category.assoc]

end Edges

namespace IsExternalTensorProduct

variable {V B B' C T T' : SSet.{u}} {qB : B ⟶ NFin.{u}} {qB' : B' ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}}
  {qT : T ⟶ NFin.{u}} {qT' : T' ⟶ NFin.{u}} {fB : V ⟶ B} {fB' : V ⟶ B'} {fC : V ⟶ C} {fT : V ⟶ T}
  {fT' : V ⟶ T'} {hB : B ⟶ T} {hC : C ⟶ T} {P : functorPairs qB qC fB fC ⟶ functorModule qT fT}
  (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P)

include hP

/-- **Symmetric monoidal functors take external tensor products to such.** -/
theorem comp_map (hT' : IsSymmetricMonoidal qT') {t : T ⟶ T'} (ht : IsSymMonFunctor qT qT' t)
    (e : fT ≫ t = fT') :
    IsExternalTensorProduct qB qC qT' fB fC fT' (hB ≫ t) (hC ≫ t) (P ≫ functorModule.map ht e) := by
  obtain ⟨⟨hV, hB', hC', hT⟩, ⟨hfB, hfC, hhB, hhC, eB, eC⟩, ⟨hs, hr, hc⟩, F, G, hG, hFG, hFP⟩ := hP
  subst e
  have eq : (fT ≫ t) ≫ qT' = fT ≫ qT := by rw [Category.assoc, ht.1]
  have hfT : IsSymMonFunctor (fT ≫ qT) qT fT := ⟨rfl, fun x hx => by
    rw [← eB, NatTrans.comp_app_apply]
    exact hhB.2 _ (hfB.2 x hx)⟩
  have hm := fun (x : (selfModule qT : SSet.{u}) _⦋1⦌) => selfModule.isCoCartesianEdge_map ht
    hT.isCoCartesianFibration hT'.isCoCartesianFibration (e := x)
  have ha {A : SSet.{u}} {qA : A ⟶ NFin.{u}} {fA : V ⟶ A} {hA : A ⟶ T} :
      functorModule.arrow qA fA (hA ≫ t) =
        functorModule.arrow qA fA hA ≫ (ihom (Δ[1] : SSet.{u})).map t := by
    simp only [functorModule.arrow, Functor.map_comp, Category.assoc]
  refine ⟨⟨eq ▸ hV, hB', hC', hT'⟩, ⟨eq ▸ hfB, eq ▸ hfC, ⟨?_, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩,
    by rw [← Category.assoc, eB], by rw [← Category.assoc, eC]⟩, ⟨?_, ?_, fun x hx => ?_⟩,
    F ≫ selfModule.map ht, G ≫ selfModule.map ht, ?_, ?_, ?_⟩
  · rw [Category.assoc, ht.1, hhB.1]
  · rw [NatTrans.comp_app_apply]
    exact ht.2 _ (hhB.2 x hx)
  · rw [Category.assoc, ht.1, hhC.1]
  · rw [NatTrans.comp_app_apply]
    exact ht.2 _ (hhC.2 x hx)
  · rw [Category.assoc, functorModule.map_toBase, hs]
  · rw [Category.assoc, functorModule.map_toAlgebra, hr]
  · rw [NatTrans.comp_app_apply]
    exact functorModule.isCoCartesianEdge_map ht rfl hV hT hT' hfT
      ⟨eq, fun y hy => by
        rw [NatTrans.comp_app_apply]
        exact ht.2 _ (hfT.2 y hy)⟩ (hc x hx)
  · rw [Category.assoc, selfModule.map_arrow, ha, reassoc_of% hG]
  · rw [ha, ← Category.assoc (bilinearDomain.fstVar _ _ _ _)]
    exact hFG.map (selfModule.map_toBase ht) (selfModule.map_toAlgebra ht) hm
  · rw [ha, ← Category.assoc (bilinearDomain.fstVar _ _ _ _), functorModule.map, Category.assoc,
      pullback.lift_fst, ← Category.assoc]
    exact hFP.map (selfModule.map_toBase ht) (selfModule.map_toAlgebra ht) hm

/-- **External tensor products can be taken along a symmetric monoidal functor to the first
module.** -/
theorem mapFst_comp (hB' : IsSymmetricMonoidal qB') {b : B' ⟶ B} (hb : IsSymMonFunctor qB' qB b)
    (hfB' : IsSymMonFunctor (fT ≫ qT) qB' fB') (e : fB' ≫ b = fB) :
    IsExternalTensorProduct qB' qC qT fB' fC fT (b ≫ hB) hC
      (bilinearDomain.mapFst _ _ (functorModule.map hb e) (functorModule.map_toBase hb e)
        (functorModule.map_toAlgebra hb e) ≫ P) := by
  obtain ⟨⟨hV, hB₀, hC', hT⟩, ⟨hfB, hfC, hhB, hhC, eB, eC⟩, ⟨hs, hr, hc⟩, F, G, hG, hFG, hFP⟩ := hP
  have hBm := FurtherNotions.isCommutativeModule_restrictAlong
    (FurtherNotions.isCommutativeModule_selfModule hB') hV hfB'
  have hBm₀ := FurtherNotions.isCommutativeModule_restrictAlong
    (FurtherNotions.isCommutativeModule_selfModule hB₀) hV hfB
  have hCm := FurtherNotions.isCommutativeModule_restrictAlong
    (FurtherNotions.isCommutativeModule_selfModule hC') hV hfC
  have ha : functorModule.map hb e ≫ functorModule.arrow qB fB hB =
      functorModule.arrow qB' fB' (b ≫ hB) := by
    rw [functorModule.arrow, functorModule.map, pullback.lift_fst_assoc, Category.assoc,
      selfModule.map_arrow_assoc, functorModule.arrow, Functor.map_comp]
  let j := bilinearDomain.mapFst (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC)
    (functorModule.map hb e) (functorModule.map_toBase hb e) (functorModule.map_toAlgebra hb e)
  have hj : j ≫ functorPairs.fstEdge qB qC fB fC hB =
      functorPairs.fstEdge qB' qC fB' fC (b ≫ hB) := by
    rw [bilinearDomain.mapFst_fstVar_assoc, ha]
  refine ⟨⟨hV, hB', hC', hT⟩, ⟨hfB', hfC, ⟨by rw [Category.assoc, hhB.1, hb.1], fun x hx => ?_⟩,
    hhC, by rw [← Category.assoc, e, eB], eC⟩, ⟨?_, ?_, fun x hx => ?_⟩, j ≫ F, j ≫ G, ?_, ?_, ?_⟩
  · rw [NatTrans.comp_app_apply]
    exact hhB.2 _ (hb.2 x hx)
  · rw [Category.assoc, hs, bilinearDomain.mapFst_toBase_assoc]
  · rw [Category.assoc, hr, bilinearDomain.mapFst_toAlgebra]
  · rw [NatTrans.comp_app_apply]
    exact hc _ (bilinearDomain.isCoCartesianEdge_mapFst hBm.comp_eq hBm.isCoCartesianFibration
      hBm.isCoCartesianEdge_map hCm _ _ hBm₀.comp_eq
      (fun y hy => functorModule.isCoCartesianEdge_map hb e hV hB' hB₀ hfB' hfB hy) hx)
  · rw [Category.assoc, hG, bilinearDomain.mapFst_sndVar_assoc]
  · have := hFG.precomp j
    rwa [bilinearDomain.mapFst_toBase_assoc, hj] at this
  · have := hFP.precomp j
    rwa [bilinearDomain.mapFst_toBase_assoc, hj, ← Category.assoc] at this

end IsExternalTensorProduct

end InfinityCat
