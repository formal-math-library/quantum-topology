import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.InfinityCat.BilinearRestriction
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Tensor products of modules and isomorphisms of the first factor

A tensor product of two modules is one too when the first factor is replaced by an isomorphic
module.

## Main results

* `FurtherNotions.isUniversalBilinear_mapFst`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V N N' M T E : SSet.{u}} {q : V ⟶ NFin.{u}}
  {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V} {sN' : N' ⟶ NMarked.{u} Unit} {rN' : N' ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}
  {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

/-- An isomorphism over the structure maps is a colimit-preserving linear functor. -/
theorem isCocontinuousModuleFunctor_of_iso (hN : IsCoCartesianFibration sN)
    (hN' : IsCoCartesianFibration sN') (e : N ≅ N') (hs : e.hom ≫ sN' = sN)
    (hr : e.hom ≫ rN' = rN) : IsCocontinuousModuleFunctor.{w} sN rN sN' rN' e.hom := by
  have := hN.1
  have := hN'.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre sN (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre sN' (NMarked.pt.{u} (ι := Unit) 0)
  have hs' : e.inv ≫ sN = sN' := (Iso.inv_comp_eq _).2 hs.symm
  have : IsIso (fibreMap e.hom hs (NMarked.pt.{u} (ι := Unit) 0)) :=
    ⟨fibreMap e.inv hs' _, (cancel_mono (fibre sN _).ι).1 (by simp [fibreMap]),
      (cancel_mono (fibre sN' _).ι).1 (by simp [fibreMap])⟩
  refine ⟨hr, hs, fun x hx => ?_, (isEquivalence_of_isIso _).preservesSmallColimits⟩
  refine IsCoCartesianEdge.of_isPullback (t := e.inv) (p := sN) (g := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨by rw [hs', Category.comp_id]⟩) ?_
  rwa [← NatTrans.comp_app_apply, e.hom_inv_id]

/-- Precomposition in the first variable with a colimit-preserving linear functor carries bilinear
functors to bilinear ones. -/
theorem range_pre_mapFst_le (hN : IsCommutativeModule q sN rN) (hN' : IsCommutativeModule q sN' rN')
    (hM : IsCommutativeModule q sM rM) {F : N ⟶ N'} (hs : F ≫ sN' = sN) (hr : F ≫ rN' = rN)
    (hF : IsCocontinuousModuleFunctor.{w} sN rN sN' rN' F) :
    Subcomplex.range ((modulePairs.bilinearFunctors.{w} sN' rN' sM rM sE rE).ι ≫
        (MonoidalClosed.pre (bilinearDomain.mapFst sM rM F hs hr)).app E) ≤
      modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE := by
  let j := bilinearDomain.mapFst sM rM F hs hr
  refine le_inf ?_ (range_le_fullSubcomplex _ fun x => ?_)
  · refine range_le_fibre _ _ _ ?_
    rw [Category.assoc, ← (MonoidalClosed.pre j).naturality (lift sE rE), ← Category.assoc]
    have h : (modulePairs.bilinearFunctors.{w} sN' rN' sM rM sE rE).ι ≫
        (ihom (modulePairs sN' rN' sM rM)).map (lift sE rE) =
          SSet.const (homVertexEquiv _ _ (lift
            (bilinearDomain.toBase sN' rN' sM rM ≫ NMarked.relabel NMarked.keepBoth)
            (bilinearDomain.toAlgebra sN' rN' sM rM ≫ 𝟙 V))) :=
      (congrArg
        (Subcomplex.homOfLE (inf_le_left : modulePairs.bilinearFunctors.{w} sN' rN' sM rM sE rE ≤
        fibre ((ihom _).map (lift sE rE)) _) ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _)
    rw [h, const_comp]
    refine congrArg SSet.const ?_
    refine congrArg (fun f => homVertexEquiv (modulePairs sN rN sM rM) _ f)
      ((comp_lift j _ _).trans ?_)
    rw [bilinearDomain.mapFst_toBase_assoc, ← Category.assoc, bilinearDomain.mapFst_toAlgebra]
  · obtain ⟨hx₁, hx₂⟩ := x.2
    have hx :
        modulePairs.IsBilinearFunctor.{w} sN' rN' sM rM sE rE ((homVertexEquiv _ E).symm x.1) :=
      (vertex_mem_fullSubcomplex_iff x.1).1 hx₂
    change modulePairs.IsBilinearFunctor.{w} sN rN sM rM sE rE _
    convert hx.comp_mapFst hN.comp_eq hN.isCoCartesianFibration hN.isCoCartesianEdge_map hM
      hN'.comp_eq hs hr hF
    rw [Equiv.symm_apply_eq]
    exact congrArg (((MonoidalClosed.pre j).app E).app _)
      ((homVertexEquiv _ E).apply_symm_apply x.1).symm

/-- **The first factor of a tensor product may be replaced by an isomorphic module.** -/
theorem isUniversalBilinear_mapFst {P : modulePairs sN' rN' sM rM ⟶ T}
    (h : IsUniversalBilinear.{w} q sN' rN' sM rM sT rT P)
    (hN : IsPresentableCommutativeModule.{w} q sN rN) (e : N ≅ N') (hs : e.hom ≫ sN' = sN)
    (hr : e.hom ≫ rN' = rN) :
    IsUniversalBilinear.{w} q sN rN sM rM sT rT
      (bilinearDomain.mapFst sM rM e.hom hs hr ≫ P) := by
  obtain ⟨hN', hM, hT, hP, -⟩ := id h
  have hs' : e.inv ≫ sN = sN' := (Iso.inv_comp_eq _).2 hs.symm
  have hr' : e.inv ≫ rN = rN' := (Iso.inv_comp_eq _).2 hr.symm
  have hF := isCocontinuousModuleFunctor_of_iso.{w} hN.1.isCoCartesianFibration
    hN'.1.isCoCartesianFibration e hs hr
  have hF' := isCocontinuousModuleFunctor_of_iso.{w} hN'.1.isCoCartesianFibration
    hN.1.isCoCartesianFibration e.symm hs' hr'
  have hP' := hP.comp_mapFst hN.1.comp_eq hN.1.isCoCartesianFibration hN.1.isCoCartesianEdge_map
    hM.1 hN'.1.comp_eq hs hr hF
  rw [isUniversalBilinear_iff hP'] 
  refine ⟨hN, hM, hT, fun E sE rE hE => ?_⟩
  have hR := ((isUniversalBilinear_iff hP).1 h).2.2.2 E sE rE hE
  let j := bilinearDomain.mapFst sM rM e.hom hs hr
  let j' := bilinearDomain.mapFst sM rM e.inv hs' hr'
  have hj : j ≫ j' = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp [j, j']
  have hj' : j' ≫ j = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp [j, j']
  let R := Subcomplex.lift _ (range_pre_mapFst_le (sE := sE) (rE := rE) hN.1 hN'.1 hM.1 hs hr hF)
  let R' := Subcomplex.lift _
    (range_pre_mapFst_le (sE := sE) (rE := rE) hN'.1 hN.1 hM.1 hs' hr' hF')
  have hp : (MonoidalClosed.pre j).app E ≫ (MonoidalClosed.pre j').app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hj', MonoidalClosed.pre_id]
    rfl
  have hp' : (MonoidalClosed.pre j').app E ≫ (MonoidalClosed.pre j).app E = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, hj, MonoidalClosed.pre_id]
    rfl
  have hRι : R ≫ (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι = _ := Subcomplex.lift_ι _ _
  have hRι' : R' ≫ (modulePairs.bilinearFunctors.{w} sN' rN' sM rM sE rE).ι = _ :=
    Subcomplex.lift_ι _ _
  have : IsIso R := ⟨R', by
    refine (cancel_mono (modulePairs.bilinearFunctors.{w} sN' rN' sM rM sE rE).ι).1 ?_
    rw [Category.assoc, hRι', reassoc_of% hRι, hp, Category.comp_id, Category.id_comp], by
    refine (cancel_mono (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι).1 ?_
    rw [Category.assoc, hRι, reassoc_of% hRι', hp', Category.comp_id, Category.id_comp]⟩
  have hc : bilinearRestriction hP' = bilinearRestriction hP ≫ R := by
    refine (cancel_mono (modulePairs.bilinearFunctors.{w} sN rN sM rM sE rE).ι).1 ?_
    rw [Category.assoc, hRι, bilinearRestriction_ι, reassoc_of% bilinearRestriction_ι hP,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  simpa [hc] using hR.iso_comp_iso (Iso.refl _) (asIso R)

end FurtherNotions
