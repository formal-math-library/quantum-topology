/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.Ribbon.Proofs.Completion.CompleteRibbon
import Canon.Lemmas.Checks.Proofs.HigherFusion.UniversalCompletion
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.InnerCompletion

/-!
# The universal property of completions of ribbon categories

The completion of an extension to rotated pictures is defined by its underlying map of deloopings, a
Dwyer–Kan equivalence. It is the value of the left adjoint to the inclusion of the ribbon
categories, which are complete, into the extensions, which are flagged: ribbon functors from it to
ribbon categories are those from the extension, and every extension has one.

## Main results

* `HigherFusion.RotatedPictureExtension.IsRibbonCompletion.isWeakEquivalence_precomp`
* `HigherFusion.RotatedPictureExtension.exists_isRibbonCompletion`
* `HigherFusion.RotatedPictureExtension.exists_isRibbonCompletion_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion
open Canon (mapSpace IsLevelwiseWeakEquivalence)
open Canon.InjectiveReplacement (unit isInjectivelyFibrant isLevelwiseWeakEquivalence_unit)

namespace StatementNotions.RibbonCompletion

/-- A map of diagrams on pictures that lies over a map of deloopings is inverted by the values of a
delooping exactly when the delooping inverts the map of deloopings. -/
theorem isWeakEquivalence_precomp_iff_of_comparison {C : RotatedPictureExtension}
    {T S : NUpleSimplicialSpace.{0} 3} {c : C.Y ⟶ T} {Z : PictureCellᵒᵖ ⥤ SSet.{0}} {η : C.G ⟶ Z}
    {d : (coherentNat (BoxCell.toPicture.op ⋙ Z) (BoxCell.toIndex.op ⋙ T)) _⦋0⦌}
    (hd : ∀ J, IsWeakEquivalence (coherentNat.component d J))
    (h : SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
        (BoxCell.toIndex.op ⋙ T)).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((coherentNat.postcomp (BoxCell.toPicture.op ⋙ C.G)
        (Functor.whiskerLeft BoxCell.toIndex.op c)).app (op ⦋0⦌) C.comparison))
    (kT : ∀ K, SSet.KanComplex (T.obj K)) (kS : ∀ K, SSet.KanComplex (S.obj K)) :
    IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
      (BoxCell.toIndex.op ⋙ S)) ↔ IsWeakEquivalence (coherentNat.precomp c S) := by
  rw [π₀_mk_eq_iff, strictMap_precomp, strictMap_postcomp] at h
  have fT := isInjectivelyFibrant (Y := BoxCell.toIndex.op ⋙ T) fun J => kT _
  have fS := isInjectivelyFibrant (Y := BoxCell.toIndex.op ⋙ S) fun J => kS _
  have lw : ∀ {A B : BoxCellᵒᵖ ⥤ SSet.{0}} {f : A ⟶ B}, IsLevelwiseWeakEquivalence f →
      Canon.IsWeakEquivalence (mapSpace.precomp f
        (Canon.InjectiveReplacement.obj (BoxCell.toIndex.op ⋙ S))) := fun hf =>
    Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hf fS
  let W := Canon.InjectiveReplacement.obj (BoxCell.toIndex.op ⋙ S)
  let r := Functor.whiskerLeft BoxCell.toIndex.op c
  have e₁ : Canon.IsWeakEquivalence
        (mapSpace.precomp (Functor.whiskerLeft BoxCell.toPicture.op η ≫ strictMap d) W) ↔
      Canon.IsWeakEquivalence
        (mapSpace.precomp (Functor.whiskerLeft BoxCell.toPicture.op η) W) := by
    rw [Canon.mapSpace.precomp_comp]
    exact Canon.IsWeakEquivalence.comp_iff_right
      (lw ((isLevelwiseWeakEquivalence_strictMap_iff _).2 hd))
  have e₂ : Canon.IsWeakEquivalence
        (mapSpace.precomp (strictMap C.comparison ≫ Canon.InjectiveReplacement.map r) W) ↔
      Canon.IsWeakEquivalence (mapSpace.precomp r W) := by
    rw [Canon.mapSpace.precomp_comp, Canon.IsWeakEquivalence.comp_iff_left
        (lw ((isLevelwiseWeakEquivalence_strictMap_iff _).2 C.isWeakEquivalence_comparison)),
      ← Canon.IsWeakEquivalence.comp_iff_left (lw (isLevelwiseWeakEquivalence_unit _)),
      ← Canon.mapSpace.precomp_comp, Canon.InjectiveReplacement.unit_map,
      Canon.mapSpace.precomp_comp]
    exact Canon.IsWeakEquivalence.comp_iff_right (lw (isLevelwiseWeakEquivalence_unit _))
  rw [← isWeakEquivalence_precomp_toIndex_iff kS, isWeakEquivalence_coherentNat_precomp_iff,
    isWeakEquivalence_coherentNat_precomp_iff, ← e₁, ← e₂]
  exact ⟨isWeakEquivalence_precomp_of_π₀_eq fT h, isWeakEquivalence_precomp_of_π₀_eq fT h.symm⟩

end StatementNotions.RibbonCompletion

namespace HigherFusion.RotatedPictureExtension

open StatementNotions.RibbonCompletion

/-- **The universal property of completions**: the ribbon functors from the completion of an
extension to a ribbon category are those from the extension. -/
theorem IsRibbonCompletion.isWeakEquivalence_precomp {C : RotatedPictureExtension}
    {D : RibbonCategory} {η : C.G ⟶ D.G} (h : IsRibbonCompletion η) (E : RibbonCategory) :
    IsWeakEquivalence (coherentNat.precomp η E.G) := by
  obtain ⟨c, hc, he⟩ := h
  obtain ⟨Z, η₀, hZ, hl, hu⟩ := exists_boxLocalisation C.G
  obtain ⟨d, hd, he₀⟩ := exists_comparison_of_localisation C
    (isInnerCompletion_of_isDwyerKanEquivalence C.isPresentation.1 C.isPresentation.2.1 hc
      D.isKMonoidal) D.isKMonoidal D.hasAdjoints hZ hl hu
  have kD : ∀ K, SSet.KanComplex (D.Y.obj K) := fun K => D.isKMonoidal.1.2.1 K.unop
  have kE : ∀ K, SSet.KanComplex (E.Y.obj K) := fun K => E.isKMonoidal.1.2.1 K.unop
  exact E.isFixedPoint.isWeakEquivalence_precomp η
    (E.isFixedPoint.isWeakEquivalence_precomp_toPicture _
      ((isWeakEquivalence_precomp_iff_of_comparison D.isWeakEquivalence_comparison he kD kE).2
        ((isWeakEquivalence_precomp_iff_of_comparison hd he₀ kD kE).1
          (isWeakEquivalence_precomp_of_isKMonoidal hu E.isKMonoidal E.hasAdjoints))))

/-- **Every extension to rotated pictures has a completion.** -/
theorem exists_isRibbonCompletion (C : RotatedPictureExtension) :
    ∃ (D : RibbonCategory) (η : C.G ⟶ D.G), IsRibbonCompletion η := by
  obtain ⟨hS, hJ, T, c, hc, hT, hA⟩ := C.isPresentation
  obtain ⟨D, η, h, -⟩ := exists_ribbonCompletion C
    (isInnerCompletion_of_isDwyerKanEquivalence hS hJ hc hT) hc hT hA
  exact ⟨D, η, h⟩

/-- **Completion is left adjoint to the inclusion of the ribbon categories**, which are complete,
into the extensions to rotated pictures, which are flagged: up to an equivalence of its target, a
ribbon functor `η` from `C` to a ribbon category `D` is a completion exactly when for every ribbon
category `E` the ribbon functors from `D` to `E` are those from `C` to `E`. -/
theorem exists_isRibbonCompletion_iff {C : RotatedPictureExtension} {D : RibbonCategory}
    (η : C.G ⟶ D.G) :
    (∃ (D' : RibbonCategory) (e : D.G ⟶ D'.G), (∀ J, IsWeakEquivalence (e.app J)) ∧
      IsRibbonCompletion (η ≫ e)) ↔
      ∀ E : RibbonCategory, IsWeakEquivalence (coherentNat.precomp η E.G) := by
  refine ⟨fun ⟨D', e, he, h⟩ E => ?_, fun h => ?_⟩
  · have := h.isWeakEquivalence_precomp E
    rw [coherentNat.precomp_comp] at this
    exact .of_comp_left (Bridge.isWeakEquivalence_precomp he E.kanComplex) this
  · obtain ⟨D₀, η₀, h₀⟩ := exists_isRibbonCompletion C
    exact Checks.RibbonCompletion.exists_isRibbonCompletion_comp h h₀ h₀.isWeakEquivalence_precomp

end HigherFusion.RotatedPictureExtension
