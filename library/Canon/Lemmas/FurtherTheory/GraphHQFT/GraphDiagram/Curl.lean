import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphDiagram.EvalConj

/-!
# The morphisms of curls

* `FurtherTheory.GraphHQFT.GraphDiagram.eval_curl`: a positive curl gives the twist.
* `FurtherTheory.GraphHQFT.GraphDiagram.eval_turn_curl`: the loop may lie on either side.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.GraphDiagram

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

/-- The partial trace on the left of the crossed braiding `c_{B,A}`, where `B` is the image of `A`,
is the twist. -/
theorem coevaluation_braiding_evaluation (hS : S.IsGRibbon) {g : G} {A B : C}
    (hB : S.grading.component g B) (m : B ≅ (S.action.F g).obj A) (t : A ⟶ B)
    (ht : S.crossedTwist g B hB = m.hom ≫ (S.action.F g).map t) :
    (λ_ A).inv ≫ η_ (Bᘁ : C) B ▷ A ≫ (α_ (Bᘁ : C) B A).hom ≫
        (Bᘁ : C) ◁ ((S.braiding g B hB A).hom ≫ m.inv ▷ B) ≫ (α_ (Bᘁ : C) B B).inv ≫
          ε_ B (Bᘁ : C) ▷ B ≫ (λ_ B).hom = t := by
  have hY : S.grading.component g⁻¹ ((S.action.F g).obj (Bᘁ : C)) := by
    simpa using S.map_component g g⁻¹ _ (hS.dual_mem g B hB)
  have h₁ := CrossedRibbon.coevaluation_braiding_dualTwist S g (hS.isPivotalFunctor g) hB hY
  have h₂ : S.dualTwist g B hY ▷ B ≫ ε_ B (Bᘁ : C) = _ := hS.twist_dual g B hB hY
  have h₃ := S.hexagon_forward g B hB (Bᘁ : C) A
  have h₄ := S.braiding_naturality_right g B hB ((Bᘁ : C) ◁ t ≫ ε_ B (Bᘁ : C))
  have h₅ := S.braiding_unit_right g B hB
  have h₆ : (S.dualTwist g B hY ⊗ₘ m.inv) ≫ ε_ B (Bᘁ : C) =
      μ (S.action.F g) (Bᘁ : C) A ≫ (S.action.F g).map ((Bᘁ : C) ◁ t ≫ ε_ B (Bᘁ : C)) ≫
        η (S.action.F g) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, h₂, ht]
    simp
  have h₇ : ((S.braiding g B hB ((Bᘁ : C) ⊗ A)).hom ≫ δ (S.action.F g) (Bᘁ : C) A ▷ B) ≫
      (μ (S.action.F g) (Bᘁ : C) A ≫ (S.action.F g).map ((Bᘁ : C) ◁ t ≫ ε_ B (Bᘁ : C)) ≫
        η (S.action.F g)) ▷ B ≫ (λ_ B).hom =
      B ◁ ((Bᘁ : C) ◁ t ≫ ε_ B (Bᘁ : C)) ≫ (ρ_ B).hom := by
    rw [← cancel_mono (λ_ B).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← h₅, reassoc_of% h₄]
    rw [comp_whiskerRight, comp_whiskerRight, ← comp_whiskerRight_assoc _ _ B,
      Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 _ ⊗≫ (η_ B (Bᘁ : C) ≫ (S.braiding g B hB (Bᘁ : C)).hom) ▷ A ⊗≫
        (S.dualTwist g B hY ▷ (B ⊗ A) ≫ (Bᘁ : C) ◁ (S.braiding g B hB A).hom) ⊗≫
          ((Bᘁ : C) ◁ m.inv ≫ ε_ B (Bᘁ : C)) ▷ B ⊗≫ 𝟙 _ := by
      rw [← h₁]; monoidal
    _ = 𝟙 _ ⊗≫ η_ B (Bᘁ : C) ▷ A ⊗≫ ((S.braiding g B hB (Bᘁ : C)).hom ▷ A ≫
        (α_ ((S.action.F g).obj (Bᘁ : C)) B A).hom ≫
          (S.action.F g).obj (Bᘁ : C) ◁ (S.braiding g B hB A).hom) ⊗≫
          ((S.dualTwist g B hY ⊗ₘ m.inv) ≫ ε_ B (Bᘁ : C)) ▷ B ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ η_ B (Bᘁ : C) ▷ A ⊗≫ (((S.braiding g B hB ((Bᘁ : C) ⊗ A)).hom ≫
        δ (S.action.F g) (Bᘁ : C) A ▷ B) ≫ (μ (S.action.F g) (Bᘁ : C) A ≫
          (S.action.F g).map ((Bᘁ : C) ◁ t ≫ ε_ B (Bᘁ : C)) ≫ η (S.action.F g)) ▷ B ≫
            (λ_ B).hom) := by
      rw [← h₃, h₆]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ B (Bᘁ : C) ▷ A ≫ (B ⊗ (Bᘁ : C)) ◁ t) ⊗≫ B ◁ ε_ B (Bᘁ : C) ⊗≫ 𝟙 _ := by
      rw [h₇]; monoidal
    _ = t ⊗≫ (η_ B (Bᘁ : C) ▷ B ⊗≫ B ◁ ε_ B (Bᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = t := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The partial trace on the right of the crossed braiding followed by a morphism. -/
theorem crossedTwist_comp {g : G} {X : C} (hX : S.grading.component g X) {Y : C}
    (j : (S.action.F g).obj X ⟶ Y) :
    (ρ_ X).inv ≫ (𝟙 X ⊗ₘ η_ X (Xᘁ : C)) ≫ (α_ X X (Xᘁ : C)).inv ≫
        ((S.braiding g X hX X).hom ≫ j ▷ X ⊗ₘ 𝟙 (Xᘁ : C)) ≫ (α_ Y X (Xᘁ : C)).hom ≫
          (𝟙 Y ⊗ₘ ε_ (Xᘁ : C) X) ≫ (ρ_ Y).hom =
      S.crossedTwist g X hX ≫ j := by
  have h : S.crossedTwist g X hX = (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).inv ≫
      (S.braiding g X hX X).hom ▷ (Xᘁ : C) ≫ (α_ ((S.action.F g).obj X) X (Xᘁ : C)).hom ≫
        (S.action.F g).obj X ◁ ε_ (Xᘁ : C) X ≫ (ρ_ ((S.action.F g).obj X)).hom := rfl
  rw [h, id_tensorHom, id_tensorHom, tensorHom_id]
  simp only [comp_whiskerRight, Category.assoc, ← rightUnitor_naturality, whisker_exchange_assoc]
  simp

/-- **The morphism of a positive curl with its loop on the right is the twist.** -/
theorem eval_curl (V : Colour S) : (curl V _ rfl).eval =
    S.crossedTwist V.degree V.obj V.component_obj ≫ (V.moveIso V.degree).inv :=
  crossedTwist_comp V.component_obj (V.moveIso V.degree).inv

/-- The morphism of a curl with its loop on the left is the partial trace on the left. -/
theorem eval_turnedCurl {V W : Colour S} (h : V.move V.degree = W)
    {c : W.obj ⊗ V.obj ⟶ W.obj ⊗ W.obj}
    (hc : (GraphDiagram.crossing (.of (W, true)) (.of (V, true)) (.of (W, true))
      (congrArg (fun U => FreeMonoidalCategory.of (U, true)) (Colour.move_degree_of_eq h))).eval =
        c) :
    (turnedCurl V W h).eval = (λ_ V.obj).inv ≫ η_ (W.objᘁ : C) W.obj ▷ V.obj ≫
      (α_ _ _ V.obj).hom ≫ (W.objᘁ : C) ◁ c ≫ (α_ _ _ _).inv ≫
        ε_ W.obj (W.objᘁ : C) ▷ W.obj ≫ (λ_ W.obj).hom := by
  rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom]
  subst hc
  rfl

omit [PivotalCategoryB C] [RightRigidCategory C] in
/-- The object of a colour on which its own degree acts keeps the degree. -/
theorem component_move_degree (V : Colour S) :
    S.grading.component V.degree (V.move V.degree).obj := by
  have h := (V.move V.degree).component_obj
  rwa [V.degree_move_degree] at h

/-- The morphism of the curl of a colour on which its own degree acts is again the twist. -/
theorem eval_conj_curl (V : Colour S) : ((curl V _ rfl).conj V.degree).eval ≫
      ((V.move V.degree).moveIso V.degree).hom =
    S.crossedTwist V.degree _ (component_move_degree V) := by
  have h : (moveRow S (rowDegree (.of (V.move V.degree, true)))).obj
      (.of (V.move V.degree, true)) = .of ((V.move V.degree).move V.degree, true) :=
    congrArg (fun g => FreeMonoidalCategory.of ((V.move V.degree).move g, true))
      V.degree_move_degree
  have hc : (GraphDiagram.crossing _ _ _ h).eval =
      (S.braiding _ _ (component_move_degree V) (V.move V.degree).obj).hom ≫
        ((V.move V.degree).moveIso V.degree).inv ▷ _ :=
    (eval_crossing h).trans (crossingIso_comp_eqToHom V.degree_move_degree _
      (component_move_degree V) (.of (V.move V.degree, true)))
  have ht := crossedTwist_comp (component_move_degree V)
    ((V.move V.degree).moveIso V.degree).inv
  rw [← hc, Iso.eq_comp_inv] at ht
  exact ht

/-- The twist of the image of a colour is the image of the twist. -/
theorem crossedTwist_move_degree (hF : ∀ g, IsPivotalFunctor (S.action.F g)) (V : Colour S) :
    S.crossedTwist V.degree _ (component_move_degree V) = (V.moveIso V.degree).hom ≫
      (S.action.F V.degree).map
        (S.crossedTwist V.degree V.obj V.component_obj ≫ (V.moveIso V.degree).inv) := by
  rw [← eval_conj_curl, ← eval_curl]
  exact eval_conj hF V.degree (curl V _ rfl)

/-- **The morphism of a positive curl does not depend on the side of its loop.** -/
theorem eval_turn_curl (hS : S.IsGRibbon) {V W : Colour S} (h : V.move V.degree = W) :
    (curl V W h).eval = (turnedCurl V W h).eval := by
  subst h
  have hc : (GraphDiagram.crossing (.of (V.move V.degree, true)) (.of (V, true))
      (.of (V.move V.degree, true)) (congrArg (fun U => FreeMonoidalCategory.of (U, true))
        (Colour.move_degree_of_eq rfl))).eval =
      (S.braiding _ _ (component_move_degree V) V.obj).hom ≫ (V.moveIso V.degree).inv ▷ _ :=
    (eval_crossing _).trans
      (crossingIso_comp_eqToHom V.degree_move_degree _ (component_move_degree V) (.of (V, true)))
  exact (eval_curl V).trans ((eval_turnedCurl rfl hc).trans (coevaluation_braiding_evaluation hS
    (component_move_degree V) (V.moveIso V.degree) _
      (crossedTwist_move_degree hS.isPivotalFunctor V))).symm

end FurtherTheory.GraphHQFT.GraphDiagram

end
