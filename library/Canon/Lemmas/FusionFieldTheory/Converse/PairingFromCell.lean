/-
The exact pairing of an adjunction cell, with its evaluation and coevaluation.
-/
import Canon.Lemmas.CobordismLow.DimensionOne.BarPairing

/-!
# The evaluation and the coevaluation of an adjunction cell

An adjunction cell in a diagram of categories over Segal's category gives an exact pairing whose
evaluation and coevaluation are the whiskered counit and unit of the cell, composed with
isomorphisms.

* `FusionFieldTheory.exists_exactPairing_whiskered`
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Prod Simplicial HigherCat
open CobordismLow.DualLink

namespace FusionFieldTheory

variable {P : SegalGamma ⥤ Cat.{v, u}}

/-- An adjunction cell gives an exact pairing of the second and third edge, with evaluation and
coevaluation the whiskered counit and unit up to isomorphisms. -/
theorem exists_exactPairing_whiskered (hP : SegalDiagram P) {W : gammaLevel P 4}
    (c : AdjunctionData P W) :
    letI := hP.monoidalCategory
    ∃ p : ExactPairing ((gammaPr P (edge 1 2)).obj W) ((gammaPr P (edge 2 3)).obj W),
      (∃ i j, IsIso i ∧ IsIso j ∧ p.evaluation' =
        i ≫ (face 2 c.D : (gammaPr P (edge 0 2)).obj W ⟶ (gammaPr P (edge 2 2)).obj W) ≫ j) ∧
      ∃ i j, IsIso i ∧ IsIso j ∧ p.coevaluation' =
        i ≫ (face 0 c.C : (gammaPr P (edge 1 1)).obj W ⟶ (gammaPr P (edge 1 3)).obj W) ≫ j := by
  let := hP.monoidalCategory
  let u := fun a ↦ unitEdge hP W a
  let s (a b c : Fin 5) (h : a ≤ b := by decide) (h' : b ≤ c := by decide) := edgeSplit a b c h h'
  let t₀ : (gammaPr P (edge 1 2)).obj W ⟶ (gammaPr P (edge 3 4)).obj W := face 0 c.T.hom
  let t₂ : (gammaPr P (edge 2 3)).obj W ⟶ (gammaPr P (edge 0 1)).obj W := face 2 c.T.inv
  let j := hP.foldIso (W := W) (s 1 2 3) (Iso.refl _) (Iso.refl _)
  let η := (u 1).hom ≫ (face 0 c.C : _ ⟶ (gammaPr P (edge 1 3)).obj W) ≫ j.inv
  let ε := hP.fold (s 0 1 2) t₂ (𝟙 _) ≫
    (face 2 c.D : _ ⟶ (gammaPr P (edge 2 2)).obj W) ≫ (u 2).inv
  have hε : ε ≫ (u 2).hom =
      hP.fold (s 2 3 4) (𝟙 _) t₀ ≫ (face 0 c.B : _ ⟶ (gammaPr P (edge 2 2)).obj W) := by
    rw [c.counit_eq, ← Category.assoc (hP.fold (s 2 3 4) (𝟙 _) t₀),
      fold_comp_image (triangle_face_two 2 3 4 _ _) (triangle_face_zero 2 3 4 _ _) _
        (triangle_face_two 0 1 2 _ _) (triangle_face_zero 0 1 2 _ _) _ hP _ (s 0 1 2),
      Category.id_comp, show t₀ ≫ _ = 𝟙 _ from image_hom_comp_image_inv _ _ _ c.T]
    simp [ε, t₂]
  have hη : η ≫ j.hom = (u 3).hom ≫ (face 2 c.A : _ ⟶ (gammaPr P (edge 1 3)).obj W) := by
    rw [c.unit_eq, ← Category.assoc (u 3).hom,
      unitEdge_comp_image hP 3 1 _ _ _ _]
    simp [η, u]
  have hj : j.hom = hP.fold (s 1 2 3) (𝟙 _) (𝟙 _) := rfl
  have ht₂ : IsIso t₂ := ⟨face 2 c.T.hom, image_inv_comp_image_hom _ _ _ c.T,
    image_hom_comp_image_inv _ _ _ c.T⟩
  refine ⟨{ coevaluation' := η, evaluation' := ε, coevaluation_evaluation' := ?_,
            evaluation_coevaluation' := ?_ },
    ⟨hP.fold (s 0 1 2) t₂ (𝟙 _), (u 2).inv, inferInstance, inferInstance, rfl⟩,
    ⟨(u 1).hom, j.inv, inferInstance, inferInstance, rfl⟩⟩
  · rw [Iso.eq_comp_inv, Category.assoc, Category.assoc]
    change hP.tensorFunctor.map (𝟙 _ ×ₘ η) ≫ (hP.assocIso _ _ _).inv ≫
      hP.tensorFunctor.map (ε ×ₘ 𝟙 _) ≫ (hP.leftIso _).hom = (hP.rightIso _).hom
    have h₁ := fold_comp_image (triangle_face_two 0 2 3 _ _) (triangle_face_zero 0 2 3 _ _)
      (triangle_face_one 0 2 3 _ _) (triangle_face_two 2 2 3 _ _) (triangle_face_zero 2 2 3 _ _)
      (triangle_face_one 2 2 3 _ _) hP (s 0 2 3) (s 2 2 3) (hP.fold (s 0 1 2) t₂ (𝟙 _)) (𝟙 _) c.D
    have h₂ := fold_comp_image (triangle_face_two 0 1 1 _ _) (triangle_face_zero 0 1 1 _ _)
      (triangle_face_one 0 1 1 _ _) (triangle_face_two 0 1 3 _ _) (triangle_face_zero 0 1 3 _ _)
      (triangle_face_one 0 1 3 _ _) hP (s 0 1 1) (s 0 1 3) t₂ (u 1).hom c.C
    have fD : image P _ (triangle_face_zero 0 2 3 _ _) (triangle_face_zero 2 2 3 _ _) c.D = 𝟙 _ :=
      c.face_D
    have fC : image P _ (triangle_face_two 0 1 1 _ _) (triangle_face_two 0 1 3 _ _) c.C = 𝟙 _ :=
      c.face_C
    rw [fD, Category.id_comp] at h₁
    rw [fC, Category.comp_id] at h₂
    have h₃ := hP.assocIso_fold (s 0 1 2) (s 1 2 3) (s 0 2 3) (s 0 1 3) (W := W) t₂ (𝟙 _) (𝟙 _)
    rw [← Iso.eq_inv_comp] at h₃
    rw [← Category.comp_id (hP.leftIso _).hom, leftIso_edge hP (a := 2) (b := 3) (by decide),
      hP.map_comp_fold, Category.id_comp,
      show ε ≫ (u 2).hom = hP.fold (s 0 1 2) t₂ (𝟙 _) ≫ face 2 c.D by simp [ε],
      ← h₁, ← Category.assoc (hP.assocIso _ _ _).inv, ← h₃, ← Category.assoc, hP.map_comp_fold,
      Category.id_comp, ← hj, show η ≫ j.hom = (u 1).hom ≫ face 0 c.C by simp [η], ← h₂,
      ← rightIso_edge hP]
    simp only [Category.assoc]
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    have : IsIso t₂ := ⟨face 2 c.T.hom, image_inv_comp_image_hom _ _ _ c.T,
      image_hom_comp_image_inv _ _ _ c.T⟩
    rw [← cancel_mono t₂, Category.id_comp, Category.assoc, Category.assoc]
    exact (congrArg (t₂ ≫ ·) c.right_triangle).trans (Category.comp_id _)
  · rw [Iso.eq_comp_inv, Category.assoc, Category.assoc]
    change hP.tensorFunctor.map (η ×ₘ 𝟙 _) ≫ (hP.assocIso _ _ _).hom ≫
      hP.tensorFunctor.map (𝟙 _ ×ₘ ε) ≫ (hP.rightIso _).hom = (hP.leftIso _).hom
    have h₁ := fold_comp_image (triangle_face_two 1 2 4 _ _) (triangle_face_zero 1 2 4 _ _)
      (triangle_face_one 1 2 4 _ _) (triangle_face_two 1 2 2 _ _) (triangle_face_zero 1 2 2 _ _)
      (triangle_face_one 1 2 2 _ _) hP (s 1 2 4) (s 1 2 2) (𝟙 _) (hP.fold (s 2 3 4) (𝟙 _) t₀) c.B
    have h₂ := fold_comp_image (triangle_face_two 3 3 4 _ _) (triangle_face_zero 3 3 4 _ _)
      (triangle_face_one 3 3 4 _ _) (triangle_face_two 1 3 4 _ _) (triangle_face_zero 1 3 4 _ _)
      (triangle_face_one 1 3 4 _ _) hP (s 3 3 4) (s 1 3 4) (u 3).hom t₀ c.A
    have fB : image P _ (triangle_face_two 1 2 4 _ _) (triangle_face_two 1 2 2 _ _) c.B = 𝟙 _ :=
      c.face_B
    have fA : image P _ (triangle_face_zero 3 3 4 _ _) (triangle_face_zero 1 3 4 _ _) c.A = 𝟙 _ :=
      c.face_A
    rw [fB, Category.id_comp] at h₁
    rw [fA, Category.comp_id] at h₂
    have h₃ := hP.assocIso_fold (s 1 2 3) (s 2 3 4) (s 1 3 4) (s 1 2 4) (W := W) (𝟙 _) (𝟙 _) t₀
    rw [← Category.comp_id (hP.rightIso _).hom, rightIso_edge hP (a := 1) (b := 2) (by decide),
      hP.map_comp_fold, Category.id_comp, hε, ← h₁, ← Category.assoc (hP.assocIso _ _ _).hom, h₃,
      ← Category.assoc, hP.map_comp_fold, Category.id_comp, ← hj, hη, ← h₂, ← leftIso_edge hP]
    simp only [Category.assoc]
    rw [show t₀ ≫ _ = 𝟙 _ from c.left_triangle, Category.comp_id]

end FusionFieldTheory
