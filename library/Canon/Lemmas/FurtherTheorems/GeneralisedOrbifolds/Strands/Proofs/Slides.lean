/-
Slides of strands past the weighted vertices of lines.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Coupon
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.OneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.Intertwiner

/-!
# Slides of strands past weighted vertices

The slides of the strands of `C_A` past the vertex of three lines turn into slides past the
vertex back, and the braiding of two strands is a coupon that takes a crossing onto one sheet
past one onto the other.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.vertex_three`, `vertex_three_opposite`: three lines in the
  pattern `{1, 4}`.
* `FurtherTheorems.GeneralisedOrbifolds.vertexBar_slide_fst`, `vertexBar_slide_snd`,
  `vertexBar_slideBar_third`: the slides past the vertex back.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

/-- A contraction with the first line passes a vertex of this and a second line. -/
theorem contraction_whiskerLeft_vertexAt {M : C} (r : M ⊗ D.A ⟶ M) (j : Fin 2) :
    contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ M D.T D.T).hom ≫ M ◁ vertexAt D j =
      (α_ M D.T D.T).hom ≫ M ◁ vertexAt D j ≫ (α_ M D.T D.T).inv ≫
        contraction r D.bimodule.actLeft ▷ D.T ≫ (α_ M D.T D.T).hom := by
  have e := contraction_natural (f := 𝟙 M) (r := r) (r' := r) (by simp) (vertexAt_left D j).symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at e
  rw [← cancel_epi (α_ M D.T D.T).inv]
  simpa using e.symm

variable (D) in
/-- **Three lines in the pattern `{1, 4}`**: two vertices and a vertex back are a vertex back, a
vertex and a braiding. -/
theorem vertex_three :
    (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex ≫
        (α_ D.T D.T D.T).inv ≫ D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ D.vertexBar ≫ (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ (β_ D.T D.T).inv := by
  have h := congrArg (fun z => (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ z ≫
    D.T ◁ (β_ D.T D.T).inv) (vertex_oneFour D)
  have s := contraction_whiskerLeft_vertexAt (D.actAt 1) 0
  simp only [vertexAt, Matrix.cons_val] at s
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, D.vertex_vertexBar,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id] at h
  rw [← h, reassoc_of% s]
  simp only [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc,
    D.contraction_vertex]

variable (D) in
/-- **Three lines in the pattern `{1, 4}`** with the signs changed. -/
theorem vertex_three_opposite :
    (α_ D.T D.T D.T).inv ≫ D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertexBar ≫
        (α_ D.T D.T D.T).inv ≫ D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ (β_ D.T D.T).hom ≫ (α_ D.T D.T D.T).inv ≫ D.vertexBar ▷ D.T ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex := by
  have h := congrArg (fun z => D.T ◁ (β_ D.T D.T).hom ≫ z ≫ (α_ D.T D.T D.T).inv ≫
    D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom) (vertex_oneFour_opposite D)
  have s := contraction_whiskerLeft_vertexAt (D.actAt 1) 1
  simp only [vertexAt, Matrix.cons_val] at s
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, D.vertex_vertexBar,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at h
  rw [← h, ← s, ← comp_whiskerRight_assoc, D.vertexBar_contraction]

variable (X : D.CrossingObject)

/-- The slide onto the first sheet past the vertex back. -/
theorem vertexBar_slide_fst :
    dblCross (X.sigma 0) (X.sigma 0) ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 0) (β_ D.T X.X).inv := by
  simpa [crossLeftwards, vertexAt] using slide_first X

/-- The slide between the sheets past the vertex back. -/
theorem vertexBar_slide_snd :
    dblCross (X.sigma 0) (X.sigma 1) ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 1) (X.sigma 0) := by
  rw [← X.contraction_dblCross 0 1, ← D.vertexBar_vertex, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, ← reassoc_of% X.sigma_dblCross_snd, ← comp_whiskerRight,
    D.vertex_vertexBar, X.dblCross_contraction]

/-- The slide back onto the second sheet past the vertex back. -/
theorem vertexBar_slideBar_third :
    D.vertexBar ▷ X.X ≫ crossPair (X.sigmaBar 1) (X.sigmaBar 1) =
      crossPair (X.sigmaBar 1) (β_ X.X D.T).inv ≫ X.X ◁ D.vertexBar := by
  have hs : dblCross (X.sigma 1) (β_ X.X D.T).hom ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 1) (X.sigma 1) := by
    simpa [crossLeftwards, vertexAt] using
      slideBar_of_slide (X.isCrossing_sigma 1) (slide_second X)
  refine slide_back hs (sigmaBar_inv_absorb X 1 _ _ (Iso.hom_inv_id _))
    (sigmaBar_sigmaBar_absorb X 1 1) ?_ ?_
  · have hr : D.vertexBar ▷ D.A ≫ actSecondRight (D.actAt 1) D.T =
        actFirstRight true (D.actAt 1) D.T ≫ D.vertexBar := by
      simpa [vertexAt] using vertexAt_right D 1
    have h1 := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
      (l' := X.bimodule.actLeft) hr (by simp)
    simp only [tensorHom_id, contraction_actSecondRight, contraction_actFirstRight,
      crossLeftwards, Iso.symm_hom, Iso.symm_inv, Category.assoc] at h1
    rw [crossPair_dblCross_sigma, crossPair_dblCross_of_inv_assoc, reassoc_of% h1]
    rw [← comp_whiskerRight, D.vertexBar_contraction]
  · have s : X.below ▷ D.T ≫ (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertexBar =
        (α_ X.X D.T D.T).hom ≫ X.X ◁ D.vertexBar ≫ (α_ X.X D.T D.T).inv ≫ X.below ▷ D.T ≫
          (α_ X.X D.T D.T).hom := contraction_whiskerLeft_vertexAt X.bimodule.actRight 0
    rw [dblCross_crossPair_sigma, dblCross_crossPair_of_inv_assoc X 1 _ _ (Iso.hom_inv_id _), s,
      ← cancel_epi (α_ X.X D.T D.T).hom]
    simp only [Iso.hom_inv_id_assoc]
    rw [← reassoc_of% s, ← MonoidalCategory.whiskerLeft_comp, D.vertexBar_contraction, s]

end FurtherTheorems.GeneralisedOrbifolds

end
