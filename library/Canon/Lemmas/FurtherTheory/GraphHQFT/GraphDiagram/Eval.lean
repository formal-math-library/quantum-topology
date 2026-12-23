import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Curl
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.Slide

/-!
# The morphism of a diagram is an isotopy invariant

* `FurtherTheory.GraphHQFT.GraphDiagram.eval_eq_of_isotopic`: diagrams of isotopic graphs give the
  same morphism of a ribbon crossed category.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The crossed braiding of `A` with a tensor product, the images of the factors being given up to
isomorphism. -/
theorem braiding_tensorObj {g : G} {A : C} (hA : S.grading.component g A) {Y Z Y' Z' : C}
    (a : Y' ≅ (S.action.F g).obj Y) (b : Z' ≅ (S.action.F g).obj Z) :
    (α_ A Y Z).hom ≫ ((S.braiding g A hA (Y ⊗ Z)).hom ≫
        ((a ⊗ᵢ b) ≪≫ Functor.Monoidal.μIso (S.action.F g) Y Z).inv ▷ A) ≫ (α_ Y' Z' A).hom =
      ((S.braiding g A hA Y).hom ≫ a.inv ▷ A ⊗ₘ 𝟙 Z) ≫ (α_ Y' A Z).hom ≫
        (𝟙 Y' ⊗ₘ (S.braiding g A hA Z).hom ≫ b.inv ▷ A) := by
  have h := S.hexagon_forward g A hA Y Z
  have e : (a.inv ⊗ₘ b.inv) ▷ A ≫ (α_ Y' Z' A).hom =
      (α_ _ _ A).hom ≫ a.inv ▷ (_ ⊗ A) ≫ Y' ◁ b.inv ▷ A := by
    simp [MonoidalCategory.tensorHom_def]
  have e' : ((a ⊗ᵢ b) ≪≫ Functor.Monoidal.μIso (S.action.F g) Y Z).inv =
      δ (S.action.F g) Y Z ≫ (a.inv ⊗ₘ b.inv) := rfl
  simp only [e', tensorHom_id, id_tensorHom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [e, reassoc_of% h, whisker_exchange_assoc]
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The crossed braiding of a tensor product, the images being given up to isomorphism. -/
theorem tensorObj_braiding {g h : G} {A B : C} (hA : S.grading.component g A)
    (hB : S.grading.component h B) {Y Y' Y'' Z : C} (a : Y' ≅ (S.action.F h).obj Y)
    (b : Y'' ≅ (S.action.F g).obj Y') (c : Z ≅ (S.action.F (g * h)).obj Y) (e : Z ⟶ Y'')
    (he : e ≫ b.hom ≫ (S.action.F g).map a.hom ≫ (S.action.γ g h).hom.app Y = c.hom) :
    (α_ A B Y).inv ≫ (((S.braiding (g * h) (A ⊗ B) (S.grading.tensor_mem hA hB) Y).hom ≫
        c.inv ▷ (A ⊗ B)) ≫ e ▷ (A ⊗ B)) ≫ (α_ Y'' A B).inv =
      (𝟙 A ⊗ₘ (S.braiding h B hB Y).hom ≫ a.inv ▷ B) ≫ (α_ A Y' B).inv ≫
        ((S.braiding g A hA Y').hom ≫ b.inv ▷ A ⊗ₘ 𝟙 B) := by
  have hr := S.hexagon_reverse g h A B hA hB Y
  have hn := S.braiding_naturality_right g A hA a.inv
  have e₁ : c.inv ≫ e = (S.action.γ g h).inv.app Y ≫ (S.action.F g).map a.inv ≫ b.inv := by
    rw [Iso.inv_comp_eq, ← he]
    simp [← Functor.map_comp_assoc]
  simp only [tensorHom_id, id_tensorHom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← comp_whiskerRight_assoc, e₁]
  have e₂ : A ◁ a.inv ▷ B ≫ (α_ A Y' B).inv = (α_ A _ B).inv ≫ (A ◁ a.inv) ▷ B := by simp
  rw [reassoc_of% e₂, comp_whiskerRight (S.braiding g A hA Y').hom, ← comp_whiskerRight_assoc _ _ B,
    hn, comp_whiskerRight _ _ B, Category.assoc, ← reassoc_of% hr]
  simp

omit [PivotalCategoryB C] in
/-- A morphism between objects of one degree slides in front of a row. -/
theorem crossingIso_slide {g g' : G} (hg : g = g') {A B : C} (hA : S.grading.component g A)
    (hB : S.grading.component g' B) (f : A ⟶ B) {Y Y' : Row S} (h : (moveRow S g).obj Y = Y')
    (h' : (moveRow S g').obj Y = Y') :
    (f ⊗ₘ 𝟙 _) ≫ (crossingIso hB Y).hom ≫ eqToHom (congrArg (rowFunctor S).obj h') ▷ B =
      ((crossingIso hA Y).hom ≫ eqToHom (congrArg (rowFunctor S).obj h) ▷ A) ≫ (𝟙 _ ⊗ₘ f) := by
  subst hg h
  simpa using crossingIso_naturality_left hA hB f Y

/-- **Diagrams of isotopic coloured `G`-graphs give the same morphism.** -/
theorem eval_eq_of_isotopic (hS : S.IsGRibbon) {X Y : Row S} {f g : GraphDiagram S X Y}
    (h : Isotopic f g) : f.eval = g.eval := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact congrArg₂ (· ≫ ·) ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact congrArg₂ (· ⊗ₘ ·) ih₁ ih₂
  | id_comp f => exact Category.id_comp _
  | comp_id f => exact Category.comp_id _
  | assoc f g h => exact Category.assoc _ _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact (tensorHom_comp_tensorHom _ _ _ _).symm
  | strands_comp s t => exact (rowFunctor S).map_comp s t
  | strands_tensor s t =>
    induction s using Quotient.inductionOn
    induction t using Quotient.inductionOn
    rfl
  | associator f g h => exact associator_naturality _ _ _
  | leftUnitor f =>
    exact (congrArg (· ≫ (λ_ _).hom) (id_tensorHom _ _)).trans (leftUnitor_naturality _)
  | rightUnitor f =>
    exact (congrArg (· ≫ (ρ_ _).hom) (tensorHom_id _ _)).trans (rightUnitor_naturality _)
  | coupon_strands s f t => rfl
  | crossing_inv X Y Y' h => exact eval_crossing_comp_eval_crossingInv X Y Y' h
  | inv_crossing X Y Y' h => exact eval_crossingInv_comp_eval_crossing X Y Y' h
  | crossing_tensor X Y Y' Z Z' h h' =>
    subst h h'
    exact braiding_tensorObj (component_rowDegree X) (moveIso _ Y) (moveIso _ Z)
  | tensor_crossing X X' Y Y' Y'' h' h h'' =>
    subst h' h
    refine (congrArg (fun t => _ ≫ t ≫ _) (eval_crossing h'')).trans ?_
    refine tensorObj_braiding (component_rowDegree X) (component_rowDegree X') (moveIso _ Y)
      (moveIso _ _) (moveIso _ Y) (eqToHom (congrArg (rowFunctor S).obj h'')) ?_
    rw [moveIso_moveRow]
    simp
  | crossing_naturality_left f hf Y Y' h h' =>
    refine (congrArg (_ ≫ ·) (eval_crossing h')).trans
      (Eq.trans ?_ (congrArg (· ≫ _) (eval_crossing h)).symm)
    exact crossingIso_slide hf (component_rowDegree _) (component_rowDegree _) f.eval h h'
  | crossing_naturality_right X f =>
    have h := crossingIso_naturality_right (component_rowDegree X)
      (eval_conj hS.isPivotalFunctor (rowDegree X) f)
    rw [← id_tensorHom, ← tensorHom_id] at h
    exact h
  | cup_cap X X' h =>
    have h := (pairing h).evaluation_coevaluation'
    rw [← id_tensorHom, ← tensorHom_id] at h
    exact h
  | cap_cup X X' h =>
    have h := (pairing h).coevaluation_evaluation'
    rw [← id_tensorHom, ← tensorHom_id] at h
    exact h
  | cup_unit => exact (unitors_inv_equal (C := C)).symm
  | cup_tensor X X' Y Y' h h' => exact eval_cup_tensor h h'
  | cup_slide hX hX' hY hY' _ _ _ ih => exact eval_cup_slide hX hX' hY hY' ih
  | turn_curl V W h => exact eval_turn_curl hS h

end FurtherTheory.GraphHQFT.GraphDiagram

end
