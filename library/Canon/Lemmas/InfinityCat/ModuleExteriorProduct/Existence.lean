import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Family

/-!
# Exterior products of modules of symmetric monoidal functors exist

For symmetric monoidal functors `hB : B ⟶ T` and `hC : C ⟶ T` that agree on `V` a pair `(b, c)`
has a family `(v, hB b, hC c)` in `T`, with a coCartesian edge that forgets `hB b`, as that edge
sends no point to the marked one.  Letting `hB b` act on `hC c` by a coCartesian edge gives the
exterior product (Lurie, *Higher algebra*, Definition 4.5.1.3 and Remark 4.8.4.7).

## Main results

* `InfinityCat.exists_isExternalTensorProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {V B C T : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qC : C ⟶ NFin.{u}}
  {qT : T ⟶ NFin.{u}} {fB : V ⟶ B} {fC : V ⟶ C} {fT : V ⟶ T} {hB : B ⟶ T} {hC : C ⟶ T}

/-- The homotopy of the edges of a transformation is that of the transformation. -/
theorem arrowHomotopy_transformationArrow {X Y : Type u} [Category.{0} X] [Category.{0} Y]
    {F G : X ⥤ Y} (α : F ⟶ G) : arrowHomotopy (transformationArrow α) = nerveHomotopy α := by
  rw [arrowHomotopy, transformationArrow, uncurry_curry, ← Category.assoc, comp_lift, lift_snd,
    lift_fst, lift_fst_snd, Category.id_comp]

namespace NMarked

/-- Forgetting the promoted point ends at forgetting the first marked point. -/
theorem forgetPromotedArrow_end :
    forgetPromotedArrow.{u} ≫ arrowEnd _ 1 = relabel keepSnd :=
  transformationArrow_arrowEnd_one MarkedFin.forgetPromoted

/-- Merging the promoted point ends at merging the marked points. -/
theorem mergePromotedArrow_end :
    mergePromotedArrow.{u} ≫ arrowEnd _ 1 = relabel keepBoth :=
  transformationArrow_arrowEnd_one MarkedFin.mergePromoted

/-- Forgetting and merging the promoted point start at the same set. -/
theorem forgetPromotedArrow_start :
    forgetPromotedArrow.{u} ≫ arrowEnd _ 0 = mergePromotedArrow ≫ arrowEnd _ 0 :=
  (transformationArrow_arrowEnd_zero MarkedFin.forgetPromoted).trans
    (transformationArrow_arrowEnd_zero MarkedFin.mergePromoted).symm

/-- Forgetting the promoted point is forgetting the first marked point, as pointed sets. -/
theorem forgetPromotedArrow_collapse :
    forgetPromotedArrow.{u} ≫ (ihom (Δ[1] : SSet.{u})).map collapse =
      relabel keepFst ≫ forgetMarkedArrow := by
  refine (curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) forgetPromoted_collapse).trans ?_)
  rfl

/-- Merging and forgetting the promoted point agree as pointed sets. -/
theorem mergePromotedArrow_collapse :
    mergePromotedArrow.{u} ≫ (ihom (Δ[1] : SSet.{u})).map collapse =
      forgetPromotedArrow ≫ (ihom (Δ[1] : SSet.{u})).map collapse := by
  refine (curry_natural_right _ _).symm.trans (Eq.trans (congrArg curry ?_)
    (curry_natural_right _ _))
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) mergePromoted_collapse).trans (Category.assoc _ _ _).symm)

/-- Forgetting the promoted point sends no point to the marked one. -/
theorem forgetPromotedArrow_ne_marked (w : (NMarked.{u} (Fin 2)) _⦋0⦌) (m n : ℕ)
    (f : (MarkedFin.of m : MarkedFin.{u} Unit) ⟶ MarkedFin.of n)
    (hf : ihomEdge (forgetPromotedArrow.app _ w) = (nerve.edgeMk f).edge) (i : Fin m) :
    f i ≠ MarkedPos.marked () := by
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective w
  have e : ComposableArrows.mk₁ (MarkedFin.forgetPromoted.app c) = ComposableArrows.mk₁ f :=
    (ihomEdge_curry_nerveHomotopy MarkedFin.forgetPromoted c).symm.trans hf
  exact cast (congrArg (fun P : ComposableArrows (MarkedFin.{u} Unit) 1 =>
    ∀ j : Fin (P.obj 0).card, (P.map' 0 1 (by omega) (by omega)) j ≠ MarkedPos.marked ()) e)
    (fun j => MarkedPos.sendLast_base_ne_marked j) i

end NMarked

namespace functorModule

/-- The image of an object in `T` as a module over itself lies over the image in `T` of the
family that acts. -/
theorem map_fst_toAlgebra (hh : IsSymMonFunctor qB qT hB) (e : fB ≫ hB = fT) :
    (map hh e ≫ pullback.fst _ _) ≫ selfModule.toAlgebra qT = toAlgebra qB fB ≫ fT := by
  rw [Category.assoc, pullback.condition]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fT) (map_toAlgebra hh e))

/-- The image of an object in `T` as a module over itself has the same marked set. -/
theorem map_fst_toBase (hh : IsSymMonFunctor qB qT hB) (e : fB ≫ hB = fT) :
    (map hh e ≫ pullback.fst _ _) ≫ selfModule.toBase qT = toBase qB fB :=
  (Category.assoc _ _ _).trans (map_toBase hh e)

/-- The image of an object in `T` as a module over itself is given by the image of its edge. -/
theorem map_fst_arrow (hh : IsSymMonFunctor qB qT hB) (e : fB ≫ hB = fT) :
    (map hh e ≫ pullback.fst _ _) ≫ selfModule.arrow qT = arrow qB fB hB := by
  rw [map, pullback.lift_fst, Category.assoc, selfModule.map_arrow, arrow]

/-- The edge of the image of an object lies over forgetting the marked point. -/
theorem arrow_comp (hh : IsSymMonFunctor qB qT hB) :
    arrow qB fB hB ≫ (ihom (Δ[1] : SSet.{u})).map qT =
      toBase qB fB ≫ NMarked.forgetMarkedArrow := by
  simp only [arrow, toBase, Category.assoc, ← Functor.map_comp, hh.1]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (pullback.condition
    (f := (coCartesianArrows qB).ι ≫ (ihom (Δ[1] : SSet.{u})).map qB)
    (g := NMarked.forgetMarkedArrow)))

/-- The edge of the image of an object ends at the image of the family that acts. -/
theorem arrow_end (e : fB ≫ hB = fT) :
    arrow qB fB hB ≫ arrowEnd T 1 = toAlgebra qB fB ≫ fT := by
  have h : (selfModule.arrow qB ≫ (ihom (Δ[1] : SSet.{u})).map hB) ≫ arrowEnd T 1 =
      selfModule.toAlgebra qB ≫ hB := by
    rw [selfModule.toAlgebra, Category.assoc, map_arrowEnd, Category.assoc]
  rw [← e, toAlgebra, ← pullback.condition_assoc, ← h]
  exact Category.assoc _ _ _

/-- The edge of the image of an object is coCartesian. -/
theorem isCoCartesianEdge_arrow (hh : IsSymMonFunctor qB qT hB)
    (x : (functorModule qB fB : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge qT (ihomEdge ((arrow qB fB hB).app _ x)) := by
  simp only [arrow, NatTrans.comp_app_apply, ihomEdge_ihomMap]
  exact hh.2 _ ((vertex_mem_fullSubcomplex_iff _).1
    ((pullback.fst ((coCartesianArrows qB).ι ≫ (ihom (Δ[1] : SSet.{u})).map qB)
      NMarked.forgetMarkedArrow).app _ _).2)

end functorModule

namespace functorPairs

variable (qB qC fB fC)

/-- The set with two marked points of a pair. -/
noncomputable abbrev set : functorPairs qB qC fB fC ⟶ NMarked.{u} (Fin 2) :=
  bilinearDomain.toBase (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
    (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC)

variable (hB) in
/-- The image of the first variable, as the edge that forgets it. -/
noncomputable abbrev fstEdge : functorPairs qB qC fB fC ⟶ (ihom (Δ[1] : SSet.{u})).obj T :=
  bilinearDomain.fstVar _ _ _ _ ≫ functorModule.arrow qB fB hB

variable {qB qC fB fC}

/-- The edge of the first variable lies over forgetting the promoted point. -/
theorem fstEdge_comp (hhB : IsSymMonFunctor qB qT hB) :
    fstEdge qB qC fB fC hB ≫ (ihom (Δ[1] : SSet.{u})).map qT =
      set qB qC fB fC ≫ NMarked.forgetPromotedArrow ≫
        (ihom (Δ[1] : SSet.{u})).map NMarked.collapse := by
  rw [NMarked.forgetPromotedArrow_collapse, ← Category.assoc (set qB qC fB fC),
    ← bilinearDomain.fstVar_comp, Category.assoc, functorModule.arrow_comp hhB, Category.assoc]

/-- The edge of the first variable ends at the acting family. -/
theorem fstEdge_end (eB : fB ≫ hB = fT) :
    fstEdge qB qC fB fC hB ≫ arrowEnd T 1 =
      bilinearDomain.toAlgebra (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
        (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC) ≫ fT := by
  rw [Category.assoc, functorModule.arrow_end eB, ← Category.assoc]
  rfl

/-- The image of the second variable, as an object of `T` as a module over itself. -/
noncomputable def second (hhC : IsSymMonFunctor qC qT hC) (eC : fC ≫ hC = fT) :
    functorPairs qB qC fB fC ⟶ selfModule qT :=
  bilinearDomain.sndVar _ _ _ _ ≫ functorModule.map hhC eC ≫ pullback.fst _ _

section

variable (hhC : IsSymMonFunctor qC qT hC) (eC : fC ≫ hC = fT)

/-- The image of the second variable has its marked set. -/
theorem second_toBase : (second hhC eC : functorPairs qB qC fB fC ⟶ _) ≫ selfModule.toBase qT =
    set qB qC fB fC ≫ NMarked.relabel NMarked.keepSnd := by
  rw [second, Category.assoc, functorModule.map_fst_toBase, bilinearDomain.sndVar_comp]

/-- The image of the second variable is given by the image of its edge. -/
theorem second_arrow : (second hhC eC : functorPairs qB qC fB fC ⟶ _) ≫ selfModule.arrow qT =
    bilinearDomain.sndVar _ _ _ _ ≫ functorModule.arrow qC fC hC := by
  rw [second, Category.assoc, functorModule.map_fst_arrow]

/-- The image of the second variable lies over the acting family. -/
theorem second_toAlgebra :
    (second hhC eC : functorPairs qB qC fB fC ⟶ _) ≫ selfModule.toAlgebra qT =
      bilinearDomain.toAlgebra (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB)
        (functorModule.toBase qC fC) (functorModule.toAlgebra qC fC) ≫ fT := by
  rw [second, Category.assoc, functorModule.map_fst_toAlgebra, ← Category.assoc,
    bilinearDomain.sndVar_comp_algebra]

/-- The image of the second variable is the object with its marked set and edge. -/
theorem eq_second {G : functorPairs qB qC fB fC ⟶ selfModule qT}
    (h₁ : G ≫ selfModule.arrow qT = bilinearDomain.sndVar _ _ _ _ ≫ functorModule.arrow qC fC hC)
    (h₂ : G ≫ selfModule.toBase qT = set qB qC fB fC ≫ NMarked.relabel NMarked.keepSnd) :
    G = second hhC eC := by
  refine pullback.hom_ext ((cancel_mono (coCartesianArrows qT).ι).1 ?_)
    (h₂.trans (second_toBase hhC eC).symm)
  rw [Category.assoc, Category.assoc]
  exact h₁.trans (second_arrow hhC eC).symm

end

end functorPairs

namespace IsExternalTensorProduct

variable {P : functorPairs qB qC fB fC ⟶ functorModule qT fT}
  (hP : IsExternalTensorProduct qB qC qT fB fC fT hB hC P)

include hP

/-- The functor from the first module lies under the base. -/
theorem fst_comp : fB ≫ hB = fT :=
  hP.2.1.2.2.2.2.1

/-- The functor from the second module lies under the base. -/
theorem snd_comp : fC ≫ hC = fT :=
  hP.2.1.2.2.2.2.2

/-- An exterior product merges the two marked points. -/
theorem comp_toBase : P ≫ functorModule.toBase qT fT =
    functorPairs.set qB qC fB fC ≫ NMarked.relabel NMarked.keepBoth :=
  hP.2.2.1.1

/-- An exterior product keeps the families that act. -/
theorem comp_toAlgebra : P ≫ functorModule.toAlgebra qT fT = bilinearDomain.toAlgebra _ _ _ _ :=
  hP.2.2.1.2.1

end IsExternalTensorProduct

open functorPairs in
/-- **Exterior products exist.** -/
theorem exists_isExternalTensorProduct (hV : IsSymmetricMonoidal q) (hB' : IsSymmetricMonoidal qB)
    (hC' : IsSymmetricMonoidal qC) (hT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor q qB fB)
    (hfC : IsSymMonFunctor q qC fC) (hhB : IsSymMonFunctor qB qT hB)
    (hhC : IsSymMonFunctor qC qT hC) (eB : fB ≫ hB = fT) (eC : fC ≫ hC = fT) :
    ∃ P, IsExternalTensorProduct qB qC qT fB fC fT hB hC P := by
  have hfT : IsSymMonFunctor q qT fT := ⟨by rw [← eB, Category.assoc, hhB.1, hfB.1], fun e he => by
    rw [← eB, NatTrans.comp_app_apply]
    exact hhB.2 _ (hfB.2 e he)⟩
  obtain rfl := hfT.1
  have h := FurtherNotions.isCommutativeModule_selfModule hT
  have hBm := FurtherNotions.isCommutativeModule_restrictAlong
    (FurtherNotions.isCommutativeModule_selfModule hB') hV hfB
  have hCm := FurtherNotions.isCommutativeModule_restrictAlong
    (FurtherNotions.isCommutativeModule_selfModule hC') hV hfC
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  let S := set qB qC fB fC ≫ NMarked.mergePromotedArrow
  let e₁ := fstEdge qB qC fB fC hB
  -- the families, with the edges that forget the image of the first variable
  obtain ⟨F, hF⟩ := h.exists_hasCoCartesianEdges (g := NMarked.forgetPromotedArrow)
    NMarked.forgetPromotedArrow_ne_marked (set qB qC fB fC) e₁ (second hhC eC) (fstEdge_comp hhB)
    (fun x => functorModule.isCoCartesianEdge_arrow hhB _)
    (by rw [second_toBase, NMarked.forgetPromotedArrow_end])
    ((second_toAlgebra hhC eC).trans (fstEdge_end eB).symm)
  -- let it act
  obtain ⟨ζ, hζs, hζr, rfl, hζc⟩ := h.exists_homotopy_lift F (arrowHomotopy S) (arrowHomotopy e₁)
    (by rw [arrowHomotopy_comp, arrowHomotopy_comp, fstEdge_comp hhB, Category.assoc,
      NMarked.mergePromotedArrow_collapse])
    (by rw [ι₀_arrowHomotopy, hF.comp_base.1, Category.assoc, Category.assoc,
      NMarked.forgetPromotedArrow_start])
    ((ι₀_arrowHomotopy _).trans hF.comp_algebra.1.symm)
    fun k => by
      rw [yonedaEquiv_arrowHomotopy]
      exact functorModule.isCoCartesianEdge_arrow hhB _
  let P : functorPairs qB qC fB fC ⟶ functorModule qT fT :=
    pullback.lift (ι₁ ≫ ζ) (bilinearDomain.toAlgebra _ _ _ _)
      (by rw [Category.assoc, hζr, ι₁_arrowHomotopy]; exact fstEdge_end eB)
  have hP : P ≫ pullback.fst _ _ = ι₁ ≫ ζ := pullback.lift_fst _ _ _
  refine ⟨P, ⟨hV, hB', hC', hT⟩, ⟨hfB, hfC, hhB, hhC, eB, eC⟩, ⟨?_, pullback.lift_snd _ _ _,
    fun e he => ?_⟩, _, _, second_arrow hhC eC, hF, hasCoCartesianEdges_iff.2
      ⟨ζ, hζc, rfl, hP.symm, hζs, hζr⟩⟩
  · rw [functorModule.toBase, reassoc_of% hP, hζs, ι₁_arrowHomotopy, Category.assoc,
      NMarked.mergePromotedArrow_end]
  obtain ⟨h₁, h₂⟩ := (bilinearDomain.isCoCartesianEdge_toBase_iff hBm.comp_eq
    hBm.isCoCartesianFibration hBm.isCoCartesianEdge_map hCm e).1 he
  refine h.isCoCartesianEdge_restrictAlong rfl ?_ ?_
  · rw [← NatTrans.comp_app_apply, hP]
    refine isCoCartesianEdge_app_end h.isCoCartesianFibration.1 ζ e ?_ hζc
    rw [← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp]
    refine hF.isCoCartesianEdge_start h NMarked.forgetPromotedArrow_ne_marked _ ?_ ?_
    · have hs := (selfModule.isCoCartesianEdge_toBase_iff hB'.isCoCartesianFibration _).1
        ((FurtherNotions.isCommutativeModule_selfModule hB').isCoCartesianEdge_components hV hfB h₁).1
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have e₂ : e₁ ≫ arrowEnd T 0 = bilinearDomain.fstVar _ _ _ _ ≫ pullback.fst _ _ ≫
          (selfModule.arrow qB ≫ arrowEnd B 0) ≫ hB := by
        simp only [e₁, functorModule.arrow, Category.assoc, map_arrowEnd]
      exact (congrArg (fun φ : functorPairs qB qC fB fC ⟶ T => IsCoCartesianEdge qT (φ.app _ e))
        e₂).mpr (hhB.2 _ hs)
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (h.isCoCartesianEdge_components hV hfT
        (functorModule.isCoCartesianEdge_map hhC eC hV hC' hT hfC hfT h₂)).1
  · rw [← NatTrans.comp_app_apply, show P ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
      bilinearDomain.toAlgebra, NatTrans.comp_app_apply]
    exact hBm.isCoCartesianEdge_map _ h₁

end InfinityCat
