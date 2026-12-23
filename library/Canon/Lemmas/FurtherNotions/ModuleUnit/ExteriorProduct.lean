import Canon.Lemmas.FurtherNotions.ModuleUnit.ExteriorAction
import Canon.Lemmas.FurtherNotions.ModuleUnit.Sheaves

/-!
# The exterior product with the complexes

Let `f : V ⟶ T` be a symmetric monoidal functor.  The exterior product of `V` and `T`, as modules
over `V`, is the action of `V` on `T`, so it is their tensor product over `V` if `T` is presentable.
In particular, the exterior product of the complexes and the sheaves on a perfect stack is their
tensor product over the complexes.

See more: Lurie, *Higher algebra*, Sections 4.4.1 and 4.8.1.

## Main results

* `FurtherNotions.isModuleTensorProduct_of_isExternalTensorProduct`
* `FurtherNotions.isProduct_toPoint`
* `FurtherNotions.isTensorProductOverVect_of_isExteriorProduct_point`,
  `FurtherNotions.exists_isExteriorProduct_isTensorProductOverVect`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions

variable {V T : SSet.{u}} {q : V ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}} {f : V ⟶ T}

/-- **An exterior product with the base is the tensor product**, if the module is presentable. -/
theorem isModuleTensorProduct_of_isExternalTensorProduct {i : V ⟶ V} (hi : i = 𝟙 V) {i' : T ⟶ T}
    (hi' : i' = 𝟙 T)
    (hV : IsPresentableCommutativeModule.{w} q (functorModule.toBase q i)
      (functorModule.toAlgebra q i))
    (hV' : IsPresentableCommutativeModule.{w} q (selfModule.toBase q) (selfModule.toAlgebra q))
    (hT : IsSymmetricMonoidal qT) (hf : IsSymMonFunctor q qT f)
    (hM : IsPresentableCommutativeModule.{w} q (functorModule.toBase qT f)
      (functorModule.toAlgebra qT f))
    {P : functorPairs q qT i f ⟶ functorModule qT f}
    (hP : IsExternalTensorProduct q qT qT i f f f i' P) :
    IsModuleTensorProduct.{w} q (functorModule.toBase q i) (functorModule.toAlgebra q i)
        (functorModule.toBase qT f) (functorModule.toAlgebra qT f) (functorModule.toBase qT f)
        (functorModule.toAlgebra qT f) P ∧
      IsUniversalBilinear.{w} q (functorModule.toBase q i) (functorModule.toAlgebra q i)
        (functorModule.toBase qT f) (functorModule.toAlgebra qT f) (functorModule.toBase qT f)
        (functorModule.toAlgebra qT f) P := by
  subst hi hi'
  let e : functorModule q (𝟙 V) ≅ selfModule q := asIso (pullback.fst _ _)
  have hs : e.hom ≫ selfModule.toBase q = functorModule.toBase q (𝟙 V) := rfl
  have hr : e.hom ≫ selfModule.toAlgebra q = functorModule.toAlgebra q (𝟙 V) :=
    pullback.condition.trans (Category.comp_id _)
  have hs' : e.inv ≫ functorModule.toBase q (𝟙 V) = selfModule.toBase q := by
    rw [← hs, e.inv_hom_id_assoc]
  have hr' : e.inv ≫ functorModule.toAlgebra q (𝟙 V) = selfModule.toAlgebra q := by
    rw [← hr, e.inv_hom_id_assoc]
  have ha := isSelfAction_of_isExternalTensorProduct hV'.1.isSymmetricMonoidal hT hf hP
    (j := bilinearDomain.mapFst _ _ e.inv hs' hr') (by
      rw [bilinearDomain.mapFst_fstVar_assoc]
      exact (congrArg (_ ≫ ·) e.inv_hom_id).trans (Category.comp_id _))
    (bilinearDomain.mapFst_sndVar ..) (bilinearDomain.mapFst_toBase ..)
  have h := isModuleTensorProduct_mapFst (ha.isModuleTensorProduct hV' hM) hV e hs hr
  have h' := isUniversalBilinear_mapFst (ha.isUniversalBilinear hV' hM) hV e hs hr
  have hj : bilinearDomain.mapFst (functorModule.toBase qT f) (functorModule.toAlgebra qT f) e.hom
      hs hr ≫ bilinearDomain.mapFst _ _ e.inv hs' hr' = 𝟙 _ := by
    refine bilinearDomain.hom_ext ?_ ?_ ?_ <;> simp
  rw [reassoc_of% hj] at h h'
  exact ⟨h, h'⟩

attribute [local instance] quasicategory_dgAlgebra

/-- The product of the point and a prestack `Y` is `Y`. -/
theorem isProduct_toPoint {k : Type u} [CommRing k] (Y : Prestack k) :
    IsProduct (toPoint Y) (𝟙 Y) := by
  have := animatedAlgebras.quasicategory k
  have : InnerFibration Y.proj := leftFibrations.innerFibration Y.property
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have h : IsIso (pullback.snd (point k).proj Y.proj) := by
    change IsIso (pullback.snd (𝟙 _) Y.proj)
    infer_instance
  have : IsIso (pullback.lift (Hom.points (toPoint Y)) (Hom.points (𝟙 Y))
      ((Hom.points_proj _).trans (Hom.points_proj (𝟙 Y)).symm)) := by
    refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (pullback.snd _ _) h ?_
    rw [pullback.lift_snd]
    change IsIso (𝟙 _)
    infer_instance
  exact isEquivalence_of_isIso _

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **The exterior product of complexes and sheaves is the tensor product over complexes**, if
the sheaves are presentable. -/
theorem isTensorProductOverVect_of_isExteriorProduct_point [Quasicategory (QCoh Y : SSet.{u + 1})]
    (hY : InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1}))
    {P : sheafPairs (point k) Y ⟶ sheafModule Y} (hP : IsExteriorProduct (toPoint Y) (𝟙 Y) P) :
    IsTensorProductOverVect P := by
  have := quasicategory_qcoh (point k)
  have hk := (isPerfectStack_point k).2.1.isPresentable
  have hq := isCoCartesianFamily_moduleFamilyProj k
  exact (isModuleTensorProduct_of_isExternalTensorProduct (pullback_toPoint_point k) (pullback_id _)
    (isPresentableCommutativeModule_sheafModule hk)
    ((isPresentableCommutativeModule_selfModule_iff (sheafTensor (point k))).2
      (isPresentablySymmetricMonoidal_sheaves hk)) (isSymmetricMonoidal_qcohProj hq Y)
    (isSymMonFunctor_pullback hq _) (isPresentableCommutativeModule_sheafModule hY) hP.2).imp_right
      fun h => h.2.2.2.2

/-- On a perfect stack there is an exterior product of complexes and sheaves, and it is the tensor
product over complexes. -/
theorem exists_isExteriorProduct_isTensorProductOverVect (hY : IsPerfectStack Y) :
    ∃ P : sheafPairs (point k) Y ⟶ sheafModule Y,
      IsExteriorProduct (toPoint Y) (𝟙 Y) P ∧ IsTensorProductOverVect P := by
  have := quasicategory_qcoh Y
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨P, hP⟩ := exists_isExternalTensorProduct (isSymmetricMonoidal_qcohProj hq (point k))
    (isSymmetricMonoidal_qcohProj hq (point k)) (isSymmetricMonoidal_qcohProj hq Y)
    (isSymmetricMonoidal_qcohProj hq Y) (isSymMonFunctor_pullback hq (toPoint (point k)))
    (isSymMonFunctor_pullback hq (toPoint Y)) (isSymMonFunctor_pullback hq (toPoint Y))
    (isSymMonFunctor_pullback hq (𝟙 Y))
    ((congrArg (· ≫ _) (pullback_toPoint_point k)).trans (Category.id_comp _))
    ((congrArg (_ ≫ ·) (pullback_id _)).trans (Category.comp_id _))
  exact ⟨P, ⟨isProduct_toPoint Y, hP⟩, isTensorProductOverVect_of_isExteriorProduct_point
    hY.2.1.isPresentable ⟨isProduct_toPoint Y, hP⟩⟩

end FurtherNotions
