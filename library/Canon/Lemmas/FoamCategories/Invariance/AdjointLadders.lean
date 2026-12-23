/-
Adjoint 1-morphisms give adjoint ladders.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Adjoint
import Canon.Lemmas.FoamCategories.Invariance.DiagramHom
import Canon.Lemmas.FoamCategories.Invariance.LadderLong
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Adjoint ladders

An adjunction of 1-morphisms of the categorified quantum group of `gl_m` through bounded weights
goes to an adjunction of their ladders, and mates go to mates.

* `FoamCat.RespectsRelations.isWebAdjoint_of_adjunction`: the adjunction of the ladders.
* `FoamCat.RespectsRelations.endFoam_conjugateEquiv`: the foam of a mate.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ} {a b : GlPresented k m} {f : a ⟶ b} {g : b ⟶ a}
  {γη γε : GlCell k m} {hη : γη ∈ glCells k a.as [] (g.1 ++ f.1)}
  {hε : γε ∈ glCells k b.as (f.1 ++ g.1) []} (hR : RespectsRelations k n m)
  (hf : WordBounded n f.1 a.as) (hg : WordBounded n g.1 b.as)

include hR hf hg

/-- **An adjunction gives adjoint ladders.** -/
theorem RespectsRelations.isWebAdjoint_of_adjunction (adj : Bicategory.Adjunction f g)
    (eη : adj.unit = cell (𝟙 a) (f ≫ g) γη hη) (eε : adj.counit = cell (g ≫ f) (𝟙 b) γε hε) :
    IsWebAdjoint k n (weightLabels n a.as) (weightLabels n b.as) (rungWord n f.1 a.as)
      (rungWord n g.1 b.as) (diagramFoam n k a.as γη) (diagramFoam n k b.as γε) := by
  have hl := adj.left_triangle
  have hr := adj.right_triangle
  simp only [leftZigzag, rightZigzag, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.refl_hom, eη, eε,
    id_eq_cell, associator_inv_eq_cell, associator_hom_eq_cell, leftUnitor_hom_eq_cell,
    leftUnitor_inv_eq_cell, rightUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, whiskerLeft_cell,
    cell_whiskerRight, cell_comp_cell] at hl hr
  simp only [cell_eq_cell_iff, map_one, one_mul, mul_one] at hl hr
  have el := genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem hR hl
  have er := genFoam_mem_ideal wordAct_dom_eq_cod foamationImage_mem hR hr
  have hlam := hf.source
  have hmu := hg.source
  simp only [map_sub, map_mul, map_one, PresentedBicategory.comp_val,
    PresentedBicategory.id_val, List.append_nil, List.nil_append] at el er
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wordAct_rungWord_of_bounded hf, f.2]
  · rw [wordAct_rungWord_of_bounded hg, g.2]
  · have h := diagramFoam_mem (n := n) hη
    rwa [rungWord_append_of_eq n f.2] at h
  · have h := diagramFoam_mem (n := n) hε
    rwa [rungWord_append_of_eq n g.2] at h
  · rw [diagramFoam_whisk (q := []) hlam hη, diagramFoam_whisk hf (by rw [f.2]; exact hε)] at el
    simpa [FoamEq, rungWord, f.2, g.2, wordAct_append] using el
  · rw [diagramFoam_whisk hg (by rw [g.2]; exact hη), diagramFoam_whisk (q := []) hmu hε] at er
    simpa [FoamEq, rungWord, f.2, g.2, wordAct_append] using er

/-- **The foam of a mate is the mate of the foam.** -/
theorem RespectsRelations.endFoam_conjugateEquiv (adj : Bicategory.Adjunction f g)
    (eη : adj.unit = cell (𝟙 a) (f ≫ g) γη hη) (eε : adj.counit = cell (g ≫ f) (𝟙 b) γε hε)
    {γ : GlCell k m} (hγ : γ ∈ glCells k a.as f.1 f.1) :
    ∃ h, hR.endFoam g (conjugateEquiv adj adj (cell f f γ hγ)) =
      WebsFrom.hom (foamMate (rungWord n g.1 b.as) (rungWord n g.1 b.as)
        (diagramFoam n k a.as γη) (diagramFoam n k b.as γε) (diagramFoam n k a.as γ)) h := by
  refine ⟨foamMate_mem (hR.isWebAdjoint_of_adjunction hf hg adj eη eε)
    (hR.isWebAdjoint_of_adjunction hf hg adj eη eε) (diagramFoam_mem hγ), ?_⟩
  rw [conjugateEquiv_apply']
  simp only [eη, eε, associator_inv_eq_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell,
    whiskerLeft_cell, cell_whiskerRight, cell_comp_cell]
  refine (hR.glFoam_cell _).trans (WebsFrom.hom_congr ?_)
  simp only [map_mul, one_mul, mul_one, whisk_whisk, List.nil_append]
  rw [diagramFoam_whisk hg (by rw [g.2]; exact hη), diagramFoam_whisk hg (by rw [g.2]; exact hγ),
    diagramFoam_whisk (q := []) hg.source hε]
  simp [foamMate, rungWord, f.2, g.2, wordAct_append, mul_assoc]

end FoamCat

end
