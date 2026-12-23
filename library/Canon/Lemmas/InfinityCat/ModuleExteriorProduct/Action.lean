import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Ends
import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.SelfAction

/-!
# Exterior products are actions

Let `hA : A ⟶ T` and `hB : B ⟶ T` be symmetric monoidal functors under `V`.  An exterior product
is the action of `T` on itself at the images of the two variables, up to an equivalence over the
sets with a marked point.

See more: Lurie, *Higher algebra*, Sections 4.4.1 and 4.8.1.

## Main definitions and results

* `InfinityCat.functorPairs.images`: the images of the two variables.
* `InfinityCat.IsExternalTensorProduct.areNaturallyEquivalentOver_action`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {V A B T : SSet.{u}} {q : V ⟶ NFin.{u}} {qA : A ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}}
  {qT : T ⟶ NFin.{u}} {fA : V ⟶ A} {fB : V ⟶ B} {fT : V ⟶ T} {hA : A ⟶ T} {hB : B ⟶ T}

namespace functorPairs

variable (hhA : IsSymMonFunctor qA qT hA) (hhB : IsSymMonFunctor qB qT hB) (eA : fA ≫ hA = fT)
  (eB : fB ≫ hB = fT)

/-- The images in `T`, as a module over itself, of the two variables of a pair. -/
noncomputable def images : functorPairs qA qB fA fB ⟶
    selfDomain qT (selfModule.toBase qT) (selfModule.toAlgebra qT) :=
  bilinearDomain.pair
    (bilinearDomain.fstVar _ _ _ _ ≫ functorModule.map hhA eA ≫ pullback.fst _ _)
    (second hhB eB) (set qA qB fA fB)
    (by rw [Category.assoc, functorModule.map_fst_toBase, bilinearDomain.fstVar_comp])
    (second_toBase hhB eB)
    (by
      rw [Category.assoc, functorModule.map_fst_toAlgebra, second_toAlgebra, ← Category.assoc]
      rfl)

/-- The images have the set of the pair. -/
theorem images_toBase :
    images hhA hhB eA eB ≫ selfDomain.toBase qT (selfModule.toBase qT) (selfModule.toAlgebra qT) =
      set qA qB fA fB :=
  bilinearDomain.pair_toBase

/-- Over the empty set the images are taken in each variable. -/
theorem fibreMap_images_ends :
    fibreMap (images hhA hhB eA eB) (images_toBase hhA hhB eA eB) (NMarked.pt 0) ≫
        bilinearDomain.ends _ _ _ _ =
      bilinearDomain.ends _ _ _ _ ≫
        (fibreMap (functorModule.map hhA eA ≫ pullback.fst _ _)
            (functorModule.map_fst_toBase hhA eA) (NMarked.pt 0) ⊗ₘ
          fibreMap (functorModule.map hhB eB ≫ pullback.fst _ _)
            (functorModule.map_fst_toBase hhB eB) (NMarked.pt 0)) := by
  have e₁ := bilinearDomain.ends_fst_ι (selfModule.toBase qT) (selfModule.toAlgebra qT)
    (selfModule.toBase qT) (selfModule.toAlgebra qT)
  have e₁' := bilinearDomain.ends_fst_ι (functorModule.toBase qA fA)
    (functorModule.toAlgebra qA fA) (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
  have e₂ := bilinearDomain.ends_snd_ι (selfModule.toBase qT) (selfModule.toAlgebra qT)
    (selfModule.toBase qT) (selfModule.toAlgebra qT)
  have e₂' := bilinearDomain.ends_snd_ι (functorModule.toBase qA fA)
    (functorModule.toAlgebra qA fA) (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
  simp only [Category.assoc] at e₁ e₁' e₂ e₂'
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [← cancel_mono (fibre (selfModule.toBase qT) (NMarked.pt 0)).ι]
    simp only [Category.assoc, tensorHom_fst_assoc, e₁, Straightening.fibreMap_ι,
      Straightening.fibreMap_ι_assoc, reassoc_of% e₁', images, bilinearDomain.pair_fstVar]
  · rw [← cancel_mono (fibre (selfModule.toBase qT) (NMarked.pt 0)).ι]
    simp only [Category.assoc, tensorHom_snd_assoc, e₂, Straightening.fibreMap_ι,
      Straightening.fibreMap_ι_assoc, reassoc_of% e₂', images, bilinearDomain.pair_sndVar, second]

end functorPairs

namespace IsExternalTensorProduct

/-- **An exterior product is the action of `T` on itself at the images of the variables.** -/
theorem areNaturallyEquivalentOver_action (hT : IsSymmetricMonoidal qT)
    (hhA : IsSymMonFunctor qA qT hA) (hhB : IsSymMonFunctor qB qT hB)
    {P : functorPairs qA qB fA fB ⟶ functorModule qT fT}
    (hP : IsExternalTensorProduct qA qB qT fA fB fT hA hB P)
    {act : selfDomain qT (selfModule.toBase qT) (selfModule.toAlgebra qT) ⟶ selfModule qT}
    (ha : IsSelfAction (FurtherNotions.isCommutativeModule_selfModule hT) act) :
    AreNaturallyEquivalentOver (selfModule.toBase qT)
      (functorPairs.images hhA hhB hP.fst_comp hP.snd_comp ≫ act) (P ≫ pullback.fst _ _) := by
  obtain ⟨S, hS, hact⟩ := (isSelfAction_iff _).1 ha
  have hTm := FurtherNotions.isCommutativeModule_selfModule hT
  have := hTm.isIsofibration.1
  have := hTm.isIsofibration.2.2.1
  have := hTm.isCoCartesianFibration.1
  let G := functorPairs.images hhA hhB hP.fst_comp hP.snd_comp
  have hG₀ := functorPairs.images_toBase hhA hhB hP.fst_comp hP.snd_comp
  have hG₁ : G ≫ selfDomain.fstVar _ _ _ ≫ selfModule.arrow qT =
      functorPairs.fstEdge qA qB fA fB hA := by
    refine (bilinearDomain.pair_fstVar_assoc ..).trans ?_
    rw [Category.assoc, functorModule.map_fst_arrow]
  have hG₂ : G ≫ selfDomain.sndVar _ _ _ = functorPairs.second hhB hP.snd_comp :=
    bilinearDomain.pair_sndVar ..
  replace hS := hS.precomp G
  replace hact := hact.precomp G
  rw [reassoc_of% hG₀, hG₁] at hS hact
  rw [hG₂] at hS
  have key := hP.hasCoCartesianEdges (𝟙 _) (by rwa [Category.id_comp, Category.id_comp])
    (by rw [Category.id_comp, functorPairs.second_arrow])
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at key
  have h := (hact.areNaturallyEquivalentOver_end hTm key
    (AreNaturallyEquivalentOver.refl _ _)).comp_of_comm (q := selfModule.toBase qT)
      (𝟙 _) (pullback.snd _ _) ((Category.id_comp _).trans hTm.toAlgebraOver_snd.symm)
  simpa only [Category.comp_id] using h

end IsExternalTensorProduct

end InfinityCat
