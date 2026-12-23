/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Strip.Strand

/-!
# Strands with isomorphic colours

The vectors of the strands of a graph are natural in their colours: they are composed with the
isomorphisms of the colours.

## Main results

* `FurtherTheory.GraphHQFT.halfStrand_comp`: the vectors at the ends of strands.
* `FurtherTheory.GraphHQFT.asOutput_comp`: strands that are turned to outputs.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Dual

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] {U V : D}

theorem mate_tensor_evaluation (u : U ≅ V) :
    ((u.invᘁ : (Uᘁ : D) ⟶ (Vᘁ : D)) ⊗ₘ u.hom) ≫ ε_ V (Vᘁ : D) = ε_ U (Uᘁ : D) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, rightAdjointMate_comp_evaluation,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- The isomorphism of duals is the dual of the inverse. -/
theorem signedIso_id_false (u : U ≅ V) (h : false = false) :
    (signedIso (𝟭 D) (Y := V) u h).hom = (u.invᘁ : (Uᘁ : D) ⟶ (Vᘁ : D)) := by
  refine signedIso_eq (𝟭 D) (Y := V) u h _ ?_
  simpa using mate_tensor_evaluation u

theorem signedIso_id_refl (U : D) {e e' : Bool} (h : e = e') :
    signedIso (𝟭 D) (Y := U) (Iso.refl U) h = eqToIso (by rw [h]; rfl) := by
  subst h
  ext
  cases e
  · exact (signedIso_id_false (Iso.refl U) rfl).trans rightAdjointMate_id
  · rfl

variable [PivotalCategoryB D]

/-- The coevaluation by which `V` is the right dual of its dual. -/
def leftCoevaluation (V : D) : 𝟙_ D ⟶ (Vᘁ : D) ⊗ V :=
  η_ (Vᘁ : D) ((Vᘁ : D)ᘁ : D) ≫ (Vᘁ : D) ◁ (PivotalCategoryB.pivotalIso V).inv

theorem leftCoevaluation_comp_mate (f : U ⟶ V) :
    leftCoevaluation U ≫ (Uᘁ : D) ◁ f = leftCoevaluation V ≫ (fᘁ : (Vᘁ : D) ⟶ (Uᘁ : D)) ▷ V := by
  have h₁ := coevaluation_comp_rightAdjointMate (fᘁ : (Vᘁ : D) ⟶ (Uᘁ : D))
  have h₂ : (PivotalCategoryB.pivotalIso U).inv ≫ f =
      ((fᘁ : (Vᘁ : D) ⟶ (Uᘁ : D))ᘁ : ((Uᘁ : D)ᘁ : D) ⟶ ((Vᘁ : D)ᘁ : D)) ≫
        (PivotalCategoryB.pivotalIso V).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact PivotalCategoryB.pivotalIso_naturality f
  rw [leftCoevaluation, leftCoevaluation, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, h₂, MonoidalCategory.whiskerLeft_comp, whisker_exchange,
    ← Category.assoc, ← Category.assoc, h₁]

/-- The evaluation of an arc at the top base of a coupon is natural. -/
theorem cap_comp (u : U ≅ V) (e : Bool) :
    ((signedIso (𝟭 D) (Y := V) u (rfl : (e != true) = (e != true))).hom ⊗ₘ
      (signedIso (𝟭 D) (Y := V) u (rfl : (e != false) = (e != false))).hom) ≫ cap V e =
        cap U e := by
  cases e
  · refine (congrArg (fun g : (Uᘁ : D) ⟶ (Vᘁ : D) => (u.hom ⊗ₘ g) ≫ leftEvaluation V)
      (signedIso_id_false u rfl)).trans ?_
    rw [MonoidalCategory.tensorHom_def', Category.assoc, mate_comp_leftEvaluation,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  · exact (congrArg (fun g : (Uᘁ : D) ⟶ (Vᘁ : D) => (g ⊗ₘ u.hom) ≫ ε_ V (Vᘁ : D))
      (signedIso_id_false u rfl)).trans (mate_tensor_evaluation u)

end Dual

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]
  {U V : D} {i j : C}

/-- A strand that comes from the right side is turned to one that starts on the left side. -/
def turnBack (V : D) (y : F.obj V ⊗ i ⟶ j) : i ⟶ F.obj (Vᘁ : D) ⊗ j :=
  (λ_ i).inv ≫ (ε F ≫ F.map (leftCoevaluation V) ≫ δ F _ _) ▷ i ≫ (α_ _ _ _).hom ≫
    F.obj (Vᘁ : D) ◁ y

theorem turnBack_comp (f : U ⟶ V) (y : F.obj V ⊗ i ⟶ j) : turnBack F U (F.map f ▷ i ≫ y) =
    turnBack F V y ≫ F.map (fᘁ : (Vᘁ : D) ⟶ (Uᘁ : D)) ▷ j := by
  have h : (ε F ≫ F.map (leftCoevaluation U) ≫ δ F _ _) ≫ F.obj (Uᘁ : D) ◁ F.map f =
      (ε F ≫ F.map (leftCoevaluation V) ≫ δ F _ _) ≫
        F.map (fᘁ : (Vᘁ : D) ⟶ (Uᘁ : D)) ▷ F.obj V := by
    simp only [Category.assoc, δ_natural_right, δ_natural_left]
    rw [← F.map_comp_assoc, leftCoevaluation_comp_mate, F.map_comp_assoc]
  simp only [turnBack, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, whisker_exchange]

omit [RightRigidCategory D] [PivotalCategoryB D] in
theorem bend_comp {A A' B B' : D} (a : A' ⟶ A) (b : B' ⟶ B) {c : A ⊗ B ⟶ 𝟙_ D} {c' : A' ⊗ B' ⟶ 𝟙_ D}
    (h : (a ⊗ₘ b) ≫ c = c') (x : i ⟶ F.obj B' ⊗ j) :
    F.map a ▷ i ≫ F.obj A ◁ (x ≫ F.map b ▷ j) ≫ (α_ _ _ _).inv ≫
      (μ F A B ≫ F.map c ≫ η F) ▷ j ≫ (λ_ j).hom =
    F.obj A' ◁ x ≫ (α_ _ _ _).inv ≫ (μ F A' B' ≫ F.map c' ≫ η F) ▷ j ≫ (λ_ j).hom := by
  rw [← h, F.map_comp_assoc, ← μ_natural_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc]
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc]

/-- **Strands that are turned to outputs** are natural in their colours. -/
theorem asOutput_comp (w : U ≅ V) {e e' : Bool} (he : e = e') (h₁ : (e != true) = (e' != true))
    (h₂ : (e != false) = (e' != false)) (x : i ⟶ F.obj (signed (e != false) U) ⊗ j) :
    F.map (signedIso (𝟭 D) (Y := V) w h₁).hom ▷ i ≫
      asOutput F V e' (x ≫ F.map (signedIso (𝟭 D) (Y := V) w h₂).hom ▷ j) = asOutput F U e x := by
  subst he
  exact bend_comp F _ _ (cap_comp w e) x

end Functor

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B L R L' R' U V U' V' : C}

theorem strand_comp (l : L' ⟶ A ⊗ L ⊗ B) (y : L ⟶ V' ⊗ R) {κ' : A ⊗ V' ⟶ U' ⊗ A}
    {κ : A ⊗ V ⟶ U ⊗ A} {a : V' ⟶ V} {w : U' ⟶ U} (h : κ' ≫ w ▷ A = A ◁ a ≫ κ)
    (r : A ⊗ R ⊗ B ⟶ R') : strand l y κ' r ≫ w ▷ R' = strand l (y ≫ a ▷ R) κ r := by
  simp only [strand, Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, h]
  simp

end Strand

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The vector of a strand is linear in the vector of its middle. -/
theorem isLinearMap_strand {A B L R L' R' U V : C} (l : L' ⟶ A ⊗ L ⊗ B) (κ : A ⊗ V ⟶ U ⊗ A)
    (r : A ⊗ R ⊗ B ⟶ R') : IsLinearMap k fun y : L ⟶ V ⊗ R => strand l y κ r where
  map_add y y' := by
    simp only [strand, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  map_smul c y := by
    simp only [strand, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- The vector at the end of a strand is linear in the vectors of its middle. -/
theorem isLinearMap_halfStrand {M : Type*} [AddCommGroup M] [Module k M] {U V : C}
    {y : M → ∀ L R : C, L ⟶ V ⊗ R} (hy : ∀ L R, IsLinearMap k fun x => y x L R)
    (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A) (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C)
    (s : Bool → Bool → ℕ) : IsLinearMap k fun x => halfStrand k (y x) κ ρ ob s where
  map_add x x' := (congrArg (strand _ · _ _) ((hy _ _).map_add x x')).trans
    ((isLinearMap_strand k _ _ _).map_add _ _)
  map_smul c x := (congrArg (strand _ · _ _) ((hy _ _).map_smul c x)).trans
    ((isLinearMap_strand k _ _ _).map_smul _ _)

/-- **The vectors at the ends of strands** are natural in the colours. -/
theorem halfStrand_comp {U V U' V' : C} (y : ∀ L R : C, L ⟶ V' ⊗ R) {κ' : ∀ A : C, A ⊗ V' ⟶ U' ⊗ A}
    {κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A} {a : V' ⟶ V} {w : U' ⟶ U} (h : ∀ A, κ' A ≫ w ▷ A = A ◁ a ≫ κ A)
    (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) :
    halfStrand k y κ' ρ ob s ≫ w ▷ _ = halfStrand k (fun L R => y L R ≫ a ▷ R) κ ρ ob s :=
  strand_comp _ _ (h _) _

end Linear

end FurtherTheory.GraphHQFT

end
