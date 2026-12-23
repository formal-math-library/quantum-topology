/-
The unit of a 3-category that contains the fusion categories has no automorphisms.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.UnitArrow
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertibleBimod
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.LabelRetract
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.SplitArrow
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Automorphisms of the unit

An invertible bimodule category over vector spaces is the category of vector spaces. So in the
homotopy category of the finite tensor categories, and in that of the fully dualizable part of a
symmetric monoidal 3-category in which the fusion categories are a full sub-3-category, the only
automorphism of the unit is the identity.

* `FurtherNotions.FusTheories.eq_id_of_isSplitMono`: the automorphisms of vector spaces.
* `FurtherNotions.FusTheories.eq_id_of_isUnitObj`: the automorphisms of a unit of the part.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat HigherFusion FurtherTheory.FusionLoops
  FurtherTheory.FusionLoops.HigherCat FurtherTheory.FusionLoops.HigherFusion

noncomputable section

namespace FurtherNotions.FusTheories

section Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- In the homotopy category of the finite tensor categories a split monomorphism from vector spaces
to vector spaces is the identity. -/
theorem eq_id_of_isSplitMono (f : (hoCat.mk (P.obj (FinTensorCat.vect ℂ)) : hoCat (A.obj (1 : ℕ))) ⟶
    hoCat.mk (P.obj (FinTensorCat.vect ℂ))) [hf : IsSplitMono f] : f = 𝟙 _ := by
  obtain ⟨a, rfl⟩ := FusionFieldTheory.exists_homMk_eq P.complete f
  obtain ⟨M, hM⟩ := P.one_essSurj a
  rw [← hoCat.homMk_eq_of_isEquivalentObj hM] at hf ⊢
  obtain ⟨N, Q, ⟨c⟩, ⟨Φ⟩⟩ := FusionAlgebraExample.exists_composite_of_isSplitMono P M hf
  let R := FinBimodCat.regular (FinTensorCat.vect ℂ)
  have : IsSemisimple R.carrier := fgModuleCat_isSemisimple
  have : Simple (C := R.carrier) (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier) :=
    inferInstanceAs (Simple (MonoidalCategory.tensorUnit (FGModuleCat ℂ)))
  have : Φ.hom.toFunctor.IsEquivalence := FinBimodCat.isEquivalence_of_equivalence Φ
  have : IsSemisimple Q.carrier := IsSemisimple.of_isEquivalence Φ.hom.toFunctor.inv
  have hz := @Simple.not_isZero _ _ _ _ (simple_obj Φ.hom.toFunctor.inv
    (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier : R.carrier))
  have : IsSemisimple M.carrier := _root_.FusionFieldTheory.isSemisimple_of_composite_vect c _ hz
  obtain ⟨e⟩ := _root_.FusionFieldTheory.nonempty_equivalence_regular_of_composite c Φ
  rw [← hoCat.homMk_eq_of_isEquivalentObj (P.one_equiv_iff.2 ⟨e⟩),
    hoCat.homMk_eq_of_isEquivalentObj (P.one_regular _), hoCat.homMk_idHom]

end Presentation

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The map from the model to the finite tensor categories is faithful on homotopy categories. -/
theorem faithful_hoCatMap_toTC :
    (hoCat.map ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).Faithful where
  map_injective {p q} f g h := by
    have hM := E.model_complete.2 (1 : ℕ)
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, rfl⟩ := FusionFieldTheory.exists_homMk_eq hM f
    obtain ⟨b, rfl⟩ := FusionFieldTheory.exists_homMk_eq hM g
    let x' := objMap (E.toFus.app (1 : ℕ)) x
    let y' := objMap (E.toFus.app (1 : ℕ)) y
    have hi := FusionFieldTheory.isComponentInclusion_homSpaceMapOfEq
      (isComponentInclusion_fusGamma E.pres (1 : ℕ)) (x := x') (y := y') rfl rfl (op (zeroIndex 2))
    have hw := isWeakEquivalence_homSpaceMapOfEq_app (E.toFus.app (1 : ℕ)) (x := x) (x' := y)
      rfl rfl (fun K => hM.2.1 K.unop) (kanComplex_fusGamma E.pres (1 : ℕ))
        (E.toFus_weakEquivalence _) (op (zeroIndex 2))
    let ι := (fusGamma.ι E.pres).app (1 : ℕ)
    have : SSet.KanComplex (((E.tc.obj (1 : ℕ)).homSpace (objMap ι x') (objMap ι y')).obj
        (op (zeroIndex 2))) := (isCompleteNFoldSegal_homSpace E.pres.complete _ _).2.1 _
    have e := fun c : ((E.model.obj (1 : ℕ)).homSpace x y).Obj => congrArg (fun t => objMap t c)
      (homSpaceMap_comp (E.toFus.app (1 : ℕ)) ((fusGamma.ι E.pres).app (1 : ℕ)) x y)
    have key := π₀_mk_eq_of_homMk_eq E.pres.complete
      ((hoCat.map_map_homMk _ a).symm.trans (h.trans (hoCat.map_map_homMk _ b)))
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (hw.bijective_mapπ₀.1
      (CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion hi ?_)))
    exact (congrArg SSet.π₀.mk (e a)).symm.trans (key.trans (congrArg SSet.π₀.mk (e b)))

/-- An automorphism of an object of the model over vector spaces is the identity. -/
theorem eq_id_of_model {v : (E.model.obj (1 : ℕ)).Obj}
    (hv : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) v) (E.pres.obj (FinTensorCat.vect ℂ)))
    (f : hoCat.mk v ⟶ hoCat.mk v) [IsIso f] : f = 𝟙 _ := by
  have := faithful_hoCatMap_toTC E
  let F := hoCat.map ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))
  obtain ⟨i⟩ : Nonempty (F.obj (hoCat.mk v) ≅ hoCat.mk (E.pres.obj (FinTensorCat.vect ℂ))) :=
    hoCat.nonempty_iso_of_isEquivalentObj hv
  have h := eq_id_of_isSplitMono E.pres (i.inv ≫ F.map f ≫ i.hom)
  rw [Iso.inv_comp_eq, Category.comp_id] at h
  exact F.map_injective ((cancel_mono i.hom).1 (by rw [h, F.map_id, Category.id_comp]))

/-- **The unit has no automorphisms.** In the homotopy category of the fully dualizable part the
only automorphism of a unit is the identity. -/
theorem eq_id_of_isUnitObj {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (f : hoCat.mk u ⟶ hoCat.mk u) [IsIso f] : f = 𝟙 _ := by
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  have hv : IsEquivalentObj (E.part.obj (1 : ℕ)) u (objMap (E.incl.app (1 : ℕ)) v) := by
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ))
      (isEquivalentObj_symm he') ?_
    exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
      isEquivalentObj_unit_image E.part_complete e' _
  let F := hoCat.map (E.incl.app (1 : ℕ))
  obtain ⟨j⟩ : Nonempty (hoCat.mk u ≅ F.obj (hoCat.mk v)) :=
    hoCat.nonempty_iso_of_isEquivalentObj hv
  have := FusionAlgebraExample.reflectsIsomorphisms_hoCatMap (E.model_complete.2 (1 : ℕ)).1
    (E.part_complete.2 (1 : ℕ)).1 (E.incl.app (1 : ℕ)) E.fullyFaithful
  obtain ⟨c, hc⟩ := FusionFieldTheory.exists_homMk_eq (E.part_complete.2 (1 : ℕ))
    (j.inv ≫ f ≫ j.hom)
  obtain ⟨k, hk⟩ := (E.fullyFaithful v v).1 c
  have hF : F.map (hoCat.homMk k) = j.inv ≫ f ≫ j.hom :=
    (hoCat.map_map_homMk _ k).trans ((hoCat.homMk_eq_of_isEquivalentObj hk).trans hc)
  have : IsIso (F.map (hoCat.homMk k)) := hF ▸ inferInstance
  have : IsIso (hoCat.homMk k) := isIso_of_reflects_iso _ F
  obtain ⟨-, w, hw⟩ := E.pres.obj_vect
  have h := eq_id_of_model E (v := v) (isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
    (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
      (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image E.pres.monoidal _ w) hw)
        (hoCat.homMk k)
  rw [h, F.map_id, eq_comm, Iso.inv_comp_eq, Category.comp_id] at hF
  exact (cancel_mono j.hom).1 (hF.trans (Category.id_comp _).symm)

end FurtherNotions.FusTheories
