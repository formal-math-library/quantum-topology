import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.LabelledSheaves
import Canon.Lemmas.SatakeTheory.SmoothCrystalsLight.Descent.Proofs.AffinePartLocalisation
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationAdjoint

/-!
# Sheaves over the Ran space are determined by their sections of colours

Families of modules without labels, embedded in the sections of colours, have equivalent sections
exactly when the sheaves over the Ran space with these sections are equivalent.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.areNaturallyEquivalent_of_labelledSheaves`: sheaves are determined by their values.
* `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_ranSheaves`,
  `SatakeTheory.ColourEmbedding.areNaturallyEquivalent_sections`: by their sections of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {N : SSet.{u + 1}} {μ μ' : N ⟶ QCoh (ranSpread X BG)}

/-- **Sheaves over the Ran space are determined by their values** at all sets of labels. -/
theorem areNaturallyEquivalent_of_labelledSheaves
    (h : AreNaturallyEquivalentOver (representationFamily.proj X BG) (labelledSheaves μ)
      (labelledSheaves μ')) :
    AreNaturallyEquivalent μ μ' := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have := (isStableCategory_qcoh (ranSpread X BG)).quasicategory
  have e (μ : N ⟶ QCoh (ranSpread X BG)) :
      nerve FurtherNotions.LabelSet.{u} ◁ (μ ≫ FurtherNotions.ranSections X BG) ≫
          MarkedPair.familyOver _ _ =
        ((β_ _ _).hom ≫ N ◁ nerveMap newLabels) ≫ labelledSheaves μ := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, FurtherNotions.ranSections_family,
      BraidedCategory.braiding_naturality_right_assoc, Category.assoc, labelledSheaves,
      whiskerLeft_comp_tensorHom_assoc, show nerveMap newLabels.{u} ≫
        nerveMap NewLabels.toLabelSet = 𝟙 _ from rfl, tensorHom_id]
  refine (FurtherNotions.isEquivalence_ranSections X BG).cancel_right
    (SmoothCrystalsLight.areNaturallyEquivalent_of_sectionFamily ?_)
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left
    ((β_ _ _).hom ≫ N ◁ nerveMap newLabels) h
  rwa [← e, ← e] at h'

variable {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  (ht : t ≫ representationFamily.proj X BG =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  {A A' : SSet.{u + 1}} {q : A ⟶ nerve PlainOperator.{u + 1}}
  {q' : A' ⟶ nerve PlainOperator.{u + 1}} {col : A ⟶ representationFamily X BG}
  {col' : A' ⟶ representationFamily X BG}
  (Y : ColourEmbedding q (representationFamily.proj X BG) col)
  (Y' : ColourEmbedding q' (representationFamily.proj X BG) col')
  {i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {i' : N ⟶ fibre q' (nerveEquiv.symm (PlainOperator.moduleObject 0))}

namespace ColourEmbedding

include ht' in
/-- **Modules with equivalent sections of colours** have equivalent sheaves over the Ran space. -/
theorem areNaturallyEquivalent_ranSheaves (hμ : Y.HasColourSections ht i μ)
    (hμ' : Y'.HasColourSections ht i' μ')
    (h : AreNaturallyEquivalent (i ≫ fibreMap Y.map Y.map_proj _)
      (i' ≫ fibreMap Y'.map Y'.map_proj _)) :
    AreNaturallyEquivalent μ μ' := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  let X₀ : PlainOperator.{u + 1} := PlainOperator.moduleObject 0
  let ev := (β_ _ _).hom ≫ colourSectionValues (representationFamily.proj X BG) X₀
  have e {A : SSet.{u + 1}} {q : A ⟶ nerve PlainOperator.{u + 1}}
      {col : A ⟶ representationFamily X BG}
      (Y : ColourEmbedding q (representationFamily.proj X BG) col)
      (i : N ⟶ fibre q (nerveEquiv.symm (PlainOperator.moduleObject 0))) :
      (β_ _ _).hom ≫ SatakeTheory.withLabels (comp_fibre_ι i) ≫ Y.restrict ≫ Y.adjoint ≫
        pullback.fst _ _ = (i ≫ fibreMap Y.map Y.map_proj _) ▷ _ ≫ ev := by
    have ha : (i ≫ fibreMap Y.map Y.map_proj _) ≫ (fibre _ _).ι = (i ≫ (fibre _ _).ι) ≫ Y.map :=
      (Category.assoc _ _ _).trans ((congrArg (i ≫ ·) (Subcomplex.lift_ι _ _)).trans
        (Category.assoc _ _ _).symm)
    rw [← Y.whiskerLeft_colourSectionValues (comp_fibre_ι i) ha,
      BraidedCategory.braiding_naturality_left_assoc]
  have h₁ := Y.areNaturallyEquivalentOver_labelledSheaves ht ht' i hμ
  have h₂ := Y'.areNaturallyEquivalentOver_labelledSheaves ht ht' i' hμ'
  have h₃ := areNaturallyEquivalentOver_values (ev := ev) (r := representationFamily.proj X BG)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (SectionFamily.isFamilyObject_values
      (m := nerveMap LabelledOperator.colours) hr (NewLabels.toFibre X₀)).comp).trans
        (braiding_hom_fst_assoc _ _ _))) h
  rw [e] at h₁ h₂
  exact areNaturallyEquivalent_of_labelledSheaves (CatTransfer.areNaturallyEquivalentOver_trans hr
    (CatTransfer.areNaturallyEquivalentOver_symm hr h₁)
    (CatTransfer.areNaturallyEquivalentOver_trans hr h₃ h₂))

include ht' in
/-- **Modules with equivalent sheaves over the Ran space** have equivalent sections of colours. -/
theorem areNaturallyEquivalent_sections (hμ : Y.HasColourSections ht i μ)
    (hμ' : Y'.HasColourSections ht i' μ') (h : AreNaturallyEquivalent μ μ') :
    AreNaturallyEquivalent (i ≫ fibreMap Y.map Y.map_proj _)
      (i' ≫ fibreMap Y'.map Y'.map_proj _) := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have hE := SectionFamily.isEquivalence_fibreMap_map (π := LabelledOperator.proj)
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (hr.of_isPullback (IsPullback.of_hasPullback _ _))
    (hr.of_isPullback (IsPullback.of_hasPullback _ _).flip) (isEquivalenceOver_coloursLast ht ht')
  have := hE.1
  have := hE.2.1
  refine hE.cancel_right ?_
  have h₁ := AreNaturallyEquivalent.trans hμ.symm ((h.comp_right _).trans hμ')
  simpa only [Category.assoc] using h₁

end ColourEmbedding

end SatakeTheory

end
