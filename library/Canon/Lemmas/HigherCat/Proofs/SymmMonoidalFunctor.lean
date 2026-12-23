/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bordism.Higher.BoundaryTheory
import Canon.HigherCat.LaxArrow
import Canon.HigherCat.SymmMonoidalFunctor
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.Proofs.LocalizationMapSpace
import Canon.Lemmas.FurtherNotions.UniversalDualizablePart.StrictFunctors
import Canon.FurtherNotions.GammaFunctor

/-!
# Symmetric monoidal functors are the 1-morphisms of the ∞-category of `Γ`-diagrams

Calaque and Scheimbauer, Definition 3.6, call a 1-morphism of the `(∞, 1)`-category of functors from
Segal's category `Γ` to complete n-fold Segal spaces a symmetric monoidal functor.  These
1-morphisms are `FurtherNotions.GammaFunctor`, for any model of the `(∞, 1)`-category of complete n-fold
Segal spaces.  The symmetric monoidal functors `HigherCat.SymmMonoidalFunctor` are the same, and the
spaces that they form are the mapping spaces of the `(∞, 1)`-category of `Γ`-diagrams.

## Main results

* `HigherCat.SymmMonoidalFunctor.exists_gammaFunctor`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat HigherCat.InftyNCat FurtherNotions
open CobordismGeneral.Localisation CobordismGeneral.Models
open FurtherTheory.FusionLoops.HigherCat (isEquivalentObj_iff_of_isCompleteNFoldSegal)

noncomputable section

namespace HigherCat.SymmMonoidalFunctor

/-- The identification of a diagram with its product with the walking cell of multi-index
`(0, …, 0)` is natural. -/
private theorem pointCell_naturality {n : ℕ} {F G : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f : F ⟶ G) :
    Functor.uncurry.map f ≫ (pointCellIso G).hom =
      (pointCellIso F).hom ≫ (Functor.uncurry.map f ▷ _) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, whiskerRight_fst]
    change _ ≫ lift _ _ ≫ fst _ _ = lift _ _ ≫ fst _ _ ≫ _
    rw [lift_fst, Category.comp_id, lift_fst_assoc, Category.id_comp]
  · rw [Category.assoc, Category.assoc, whiskerRight_snd]
    change _ ≫ lift _ _ ≫ snd _ _ = lift _ _ ≫ snd _ _
    rw [lift_snd, lift_snd]
    exact NatTrans.ext (funext fun d => SSet.comp_const _ _)

/-- **Symmetric monoidal functors are the 1-morphisms of the `(∞, 1)`-category of `Γ`-diagrams.**
Let `L` present `C` as the `(∞, 1)`-category of complete n-fold Segal spaces.  A `GammaFunctor` is a
1-morphism of the `(∞, 1)`-category of functors from `Γ` to `C`.  For functors `A` and `B` from `Γ`
to complete n-fold Segal spaces there is a map `Φ` from the symmetric monoidal functors from `A` to
`B` to the 1-morphisms from the image of `A` to the image of `B`.

Every 1-morphism is isomorphic to `Φ F` for a symmetric monoidal functor `F`, and `Φ F` and `Φ F'`
are isomorphic exactly when `F` and `F'` are equivalent.  More precisely, `Φ` is the effect on
points of a weak homotopy equivalence from the space of symmetric monoidal functors to the mapping
space.  It sends a strict map to its image, and composition with strict maps on either side to
composition with their images.

The symmetric monoidal complete n-fold Segal spaces span a full part of the `(∞, 1)`-category of
`Γ`-diagrams, so for them these are the 1-morphisms and mapping spaces of that part. -/
theorem exists_gammaFunctor {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}
    (hL : IsModel L) :
    ∃ Φ : ∀ A B : SegalGamma ⥤ InftyNCat.{u} n,
        SymmMonoidalFunctor (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _) →
          GammaFunctor (imageDiagram L A) (imageDiagram L B),
      (∀ (A B : SegalGamma ⥤ InftyNCat.{u} n)
        (G : GammaFunctor (imageDiagram L A) (imageDiagram L B)),
          ∃ F, Nonempty (SSet.Edge.CompStruct (Φ A B F) (.id _) G)) ∧
      (∀ (A B : SegalGamma ⥤ InftyNCat.{u} n)
        (F F' : SymmMonoidalFunctor (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)),
          Nonempty (SSet.Edge.CompStruct (Φ A B F) (.id _) (Φ A B F')) ↔
            IsEquivalentObj (symmMonoidalFun _ _) F F') ∧
      (∀ A B : SegalGamma ⥤ InftyNCat.{u} n, ∃ c : SSet.uliftFunctor.{u + 1, u}.obj
          (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)).core ⟶
            SSet.mapSpace (SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
              (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex (imageDiagram L B)),
        IsWeakEquivalence c ∧
          ∀ F, SSet.mapSpace.edge (SSet.yonedaEquiv.symm (c.app _ (ULift.up F))) = Φ A B F) ∧
      (∀ (A B : SegalGamma ⥤ InftyNCat.{u} n) (f : A ⟶ B), Nonempty (SSet.Edge.CompStruct
        (Φ A B (symmMonoidalFun.ofNatTrans (Functor.whiskerRight f (ObjectProperty.ι _))))
          (.id _) (imageFunctor L f))) ∧
      (∀ (A A' B : SegalGamma ⥤ InftyNCat.{u} n) (f : A ⟶ A')
        (F : SymmMonoidalFunctor (A' ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)),
          Nonempty (SSet.Edge.CompStruct (imageFunctor L f) (Φ A' B F) (Φ A B
            (NUpleSimplicialSpace.objMap
              (symmMonoidalFun.precomp (Functor.whiskerRight f (ObjectProperty.ι _)) _) F)))) ∧
      ∀ (A B B' : SegalGamma ⥤ InftyNCat.{u} n)
        (F : SymmMonoidalFunctor (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)) (g : B ⟶ B'),
          Nonempty (SSet.Edge.CompStruct (Φ A B F) (imageFunctor L g) (Φ A B'
            (symmMonoidalFun.postcompObj (Functor.whiskerRight g (ObjectProperty.ι _)) F))) := by
  have hQ := CobordismGeneral.Models.quasicategory_of_isModel hL
  have hL₁ : SSet.IsLocalizationAt (nerveEdges (diagramEquivalences (gammaValue.{u} n)))
      (diagramMap SegalGamma L) := by
    rw [diagramEquivalences_index, diagramEquivalences_inftyNCat]
    exact isLocalizationAt_diagramMap_inftyNCat (isLocalizationAt_of_isModel hL) SegalGamma
  obtain ⟨Φ, hc, h₁, h₂, h₃⟩ := exists_mapSpace_coherentNat (isKanSaturated_inftyNCat n).index hL₁
    (diagramObj_eq SegalGamma L)
  have key (A B : SegalGamma ⥤ InftyNCat.{u} n) : ∃ c : SSet.uliftFunctor.{u + 1, u}.obj
      (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)).core ⟶
        SSet.mapSpace (SSet.Fun SegalGamma.liftedNerve.{u + 1} C)
          (SSet.diagramVertex (imageDiagram L A)) (SSet.diagramVertex (imageDiagram L B)),
      IsWeakEquivalence c ∧ ∀ F, SSet.mapSpace.edge (SSet.yonedaEquiv.symm
        (c.app _ (ULift.up F))) = Φ A B ((coreIso A B).hom.app _ F) := by
    obtain ⟨c, hc, h⟩ := hc A B
    exact ⟨SSet.uliftFunctor.{u + 1, u}.map (coreIso A B).hom ≫ c,
      (isWeakEquivalence_of_isIso _).comp hc, fun F => h _⟩
  refine ⟨fun A B F => Φ A B ((coreIso A B).hom.app _ F), fun A B G => ?_, fun A B F F' => ?_, key,
    fun A B f => ?_, fun A A' B f F => ?_, fun A B B' F g => ?_⟩
  · obtain ⟨c, hc, h⟩ := key A B
    exact (exists_edge_and_iff_of_isWeakEquivalence hc h).1 G
  · obtain ⟨c, hc, h⟩ := key A B
    exact ((exists_edge_and_iff_of_isWeakEquivalence hc h).2 F F').trans
      (isEquivalentObj_iff_of_isCompleteNFoldSegal
        (Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun (A ⋙ ObjectProperty.ι _)
          (B := B ⋙ ObjectProperty.ι _) fun m => (B.obj m).property) F F').symm
  · refine (congrArg (fun φ => Nonempty (SSet.Edge.CompStruct (Φ A B φ) (.id _) (imageFunctor L f)))
      ?_).mpr (h₁ A B f)
    refine (coherentNat.precomp_ofNatTrans _ _).trans (congrArg coherentNat.ofNatTrans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pointCellIso (A ⋙ ObjectProperty.ι _)).hom_inv_id).trans (Category.id_comp _))
  · refine (congrArg (fun φ => Nonempty (SSet.Edge.CompStruct (imageFunctor L f) _ (Φ A B φ)))
      ?_).mp (h₂ A A' B f ((coreIso A' B).hom.app _ F))
    exact congrArg (fun t => t.app (op ⦋0⦌) F) ((coherentNat.precomp_comp _ _ _).symm.trans
      ((congrArg (coherentNat.precomp · (Functor.uncurry.obj (B ⋙ ObjectProperty.ι _)))
        (pointCell_naturality (Functor.whiskerRight f _))).trans (coherentNat.precomp_comp _ _ _)))
  · refine (congrArg (fun φ => Nonempty (SSet.Edge.CompStruct _ (imageFunctor L g) (Φ A B' φ)))
      ?_).mp (h₃ A B B' ((coreIso A B).hom.app _ F) g)
    exact congrArg (fun t => t.app (op ⦋0⦌) F) (coherentNat.precomp_postcomp
      (pointCellIso (A ⋙ ObjectProperty.ι _)).hom ((gammaValue n).map g)).symm

end HigherCat.SymmMonoidalFunctor
