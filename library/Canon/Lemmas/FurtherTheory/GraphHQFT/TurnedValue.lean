/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.TurnGauge
import Canon.Lemmas.FurtherTheory.GraphHQFT.TurnedPresentation
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The value of a loop that turns

* `FurtherTheory.GraphHQFT.graphValue_turned`: a loop with both ends on the upper edge of its coupon
  has as value the colour of the coupon, followed by the evaluation.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (rowAppendIso)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

section Page

omit [Preadditive C] in
/-- The trace of a morphism that factors through the unit object. -/
theorem leftTrace_of_unit {Y Z : C} (p : 𝟙_ C ⟶ Y) (q : Y ⟶ 𝟙_ C) (A : Z ≅ Y ⊗ 𝟙_ C) :
    PivotalCategoryB.leftTrace ((λ_ Z).inv ≫ (p ⊗ₘ (A.hom ≫ (q ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom)) ≫
      A.inv) = p ≫ q := by
  have h : (λ_ Z).inv ≫ (p ⊗ₘ (A.hom ≫ (q ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom)) ≫ A.inv =
      (A.hom ≫ (q ⊗ₘ 𝟙 _) ≫ (λ_ (𝟙_ C)).hom) ≫ (λ_ (𝟙_ C)).inv ≫ p ▷ _ ≫ A.inv := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality_assoc]
  have h' (f : 𝟙_ C ⟶ 𝟙_ C) : PivotalCategoryB.leftTrace f = f := by
    rw [PivotalCategoryB.leftTrace_unit, PivotalCategoryB.dim_unit, Category.id_comp]
  rw [h, PivotalCategoryB.leftTrace_comp_comm, h']
  simp [unitors_equal, unitors_inv_equal]

variable {ι : Type} {V : ι → C}

/-- **A box on the upper edge of which all strands start** and one on the lower edge of which they
end, side by side on a closed page. -/
theorem leftTrace_boxes {L₀ L₁ L₂ L₃ R : List (G × ι)} (p : rowObj S V L₀ ⟶ rowObj S V L₁)
    (q : rowObj S V L₂ ⟶ rowObj S V L₃) (h₀ : L₀ = []) (h₁ : L₁ = L₂) (h₃ : L₃ = [])
    (h : L₀ ++ (L₂ ++ []) = R) (h' : L₁ ++ (L₃ ++ []) = R) :
    PivotalCategoryB.leftTrace (eqToHom (congrArg (rowObj S V) h.symm) ≫
      ((rowAppendIso S V L₀ (L₂ ++ [])).hom ≫ (p ⊗ₘ ((rowAppendIso S V L₂ []).hom ≫ (q ⊗ₘ 𝟙 _) ≫
        (rowAppendIso S V L₃ []).inv)) ≫ (rowAppendIso S V L₁ (L₃ ++ [])).inv) ≫ 𝟙 _ ≫
          eqToHom (congrArg (rowObj S V) h')) =
      eqToHom (congrArg (rowObj S V) h₀.symm) ≫ p ≫ eqToHom (congrArg (rowObj S V) h₁) ≫ q ≫
        eqToHom (congrArg (rowObj S V) h₃) := by
  subst h₀ h₁ h₃ h
  have h₁ : 𝟙 _ ≫ p ≫ 𝟙 _ ≫ q ≫ 𝟙 _ = p ≫ q := by simp
  refine Eq.trans (congrArg PivotalCategoryB.leftTrace ?_)
    ((leftTrace_of_unit p q (rowAppendIso S V L₁ [])).trans h₁.symm)
  exact (Category.id_comp _).trans (((_ ≫= Category.id_comp _).trans (Category.comp_id _)))

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A row of two strands whose elements are neutral. -/
theorem rowIso_two {Y : Fin 2 → C} {l : Fin 2 → G × ι}
    (f : ∀ i, Y i ≅ (S.action.F (l i).1).obj (V (l i).2)) (hl : ∀ i, (l i).1 = 1)
    (h : List.ofFn l = [(1, (l 0).2), (1, (l 1).2)]) :
    (rowIso S V rfl f).hom ≫ eqToHom (congrArg (rowObj S V) h) =
      ((f 0).hom ≫ eqToHom (by rw [hl])) ⊗ₘ ((f 1).hom ≫ eqToHom (by rw [hl])) ⊗ₘ 𝟙 _ := by
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2 → ι, l = fun i => (1, j i) :=
    ⟨_, funext fun i => Prod.ext (hl i) rfl⟩
  change (((f 0).hom ⊗ₘ (((f 1).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 _)) ≫ 𝟙 _) ≫ 𝟙 _ =
    ((f 0).hom ≫ 𝟙 _) ⊗ₘ ((f 1).hom ≫ 𝟙 _) ⊗ₘ 𝟙 (𝟙_ C)
  simp only [Category.comp_id]

omit [PivotalCategoryB C] in
theorem signedIso_neutralIso {g : G} (h : 1 = g) (V : C) {e : Bool} (h') :
    (signedIso (S.action.F g) (neutralIso S h V) (rfl : e = e)).hom ≫
      eqToHom (h' : _ = (S.action.F 1).obj (signed e V)) =
        (signedIso (S.action.F 1) (neutralIso S rfl V) rfl).hom := by
  subst h
  simp

end Page

variable {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G) {V : C}
  (hV : S.grading.component 1 V) (f : 𝟙_ C ⟶ V ⊗ (Vᘁ : C) ⊗ 𝟙_ C)

/-- The loop that turns, with an arc of the colour `V` and a coupon of the colour `f`. -/
def turnedColoured : ColouredXGraph S φ where
  toXGraph := turnedGraph x
  colouring := constantColouring S (Γ := turnedLoop) _ _ x _ φ (fun _ => V) (fun _ => hV) fun _ => f

/-- **The value of a loop that turns** is the colour of its coupon, followed by the evaluation. -/
theorem graphValue_turned (U : Fin (turnedPresentation x).components → C) (hS hU) :
    (turnedPresentation x).graphValue (P := turnedColoured φ hV f) (turnedDrawing x φ) U hS hU =
      f ≫ V ◁ (ρ_ (Vᘁ : C)).hom ≫ (PivotalCategoryB.leftDualPairing V).evaluation' := by
  refine (leftTrace_boxes
    ((turnedDrawing x φ).boxHom (P := turnedColoured φ hV f) U (.inl (.inl (turnedC x))))
    ((turnedDrawing x φ).boxHom (P := turnedColoured φ hV f) U (.inl (.inr (turnedA x))))
    rfl (labels_turnedC x φ _ _ true _) rfl (turnedDrawing x φ).row_eq
    (turnedDrawing x φ).wordRow_eq).trans ?_
  let B := (turnedDrawing x φ).baseIso (P := turnedColoured φ hV f) U true (turnedC x)
  let u : V ≅ (S.action.F 1).obj V := neutralIso S rfl V
  have hB : B.hom ≫ eqToHom (congrArg (rowObj S _) (labels_turnedC x φ _ _ true _)) =
      (signedIso (S.action.F 1) u (rfl : true = true)).hom ⊗ₘ
        (signedIso (S.action.F 1) u (rfl : false = false)).hom ⊗ₘ 𝟙 (𝟙_ C) := by
    have he : ∀ {p q : (turnedGraph x).Point} (β : (turnedGraph x).Detour p q),
        GGraph.elem φ β = 1 := fun β => elem_constantGraph (Γ := turnedLoop) _ _ x _ φ β
    refine (rowIso_two _ (fun i => he _) (labels_turnedC x φ (turnedDrawing x φ).tracks
      (l := 0) (turnedDrawing x φ).turn true (turnedC x))).trans ?_
    exact congrArg₂ (fun a b => a ⊗ₘ b ⊗ₘ 𝟙 (𝟙_ C)) (signedIso_neutralIso (he _).symm V _)
      (signedIso_neutralIso (he _).symm V _)
  change 𝟙 _ ≫ (𝟙 _ ≫ f ≫ B.hom) ≫ eqToHom _ ≫
    SurgeryPresentation.Drawing.upperTurn (S.action.F 1) V true ≫ 𝟙 _ = _
  have hu := SurgeryPresentation.Drawing.signedIso_evaluation (S.action.F 1)
    (hS.isPivotalFunctor 1) u (e := false) rfl
  have ht : ((signedIso (S.action.F 1) u (rfl : true = true)).hom ⊗ₘ
      (signedIso (S.action.F 1) u (rfl : false = false)).hom ⊗ₘ 𝟙 (𝟙_ C)) ≫
        SurgeryPresentation.Drawing.upperTurn (S.action.F 1) V true =
          V ◁ (ρ_ (Vᘁ : C)).hom ≫ (PivotalCategoryB.leftDualPairing V).evaluation' :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_rightUnitor_hom _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hu)))
  rw [← ht, ← hB, Category.id_comp, Category.id_comp, Category.comp_id]
  exact (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (Category.assoc _ _ _).symm)

end FurtherTheory.GraphHQFT

end
