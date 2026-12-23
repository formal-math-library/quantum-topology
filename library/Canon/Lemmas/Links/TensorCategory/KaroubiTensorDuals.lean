import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.CategoryTheory.KaroubiRibbon

/-!
# Duals of tensor products in the idempotent completion

In a monoidal category with right duals, the dual of `X ⊗ Y` is compared with `Yᘁ ⊗ Xᘁ` by a
canonical isomorphism. In the idempotent completion, or Karoubi envelope, the same isomorphism
compares the duals of `(X, p) ⊗ (Y, q)`, cut down by the idempotents.

* `Published.TensorCategory.karoubi_tensor_evaluation`: the evaluation of a tensor product.
* `Published.TensorCategory.karoubi_rightDualTensorIso_inv`: the comparison isomorphism.
-/

universe v u

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory Idempotents

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The evaluation of a tensor product of two pairings, with its associators written out. -/
theorem tensor_evaluation_eq {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫
      Y₂ ◁ ((α_ Y₁ X₁ X₂).inv ≫ ε_ X₁ Y₁ ▷ X₂ ≫ (λ_ X₂).hom) ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]; monoidal

variable {X X' Y Y' : C} {p : X ⟶ X} {p' : X' ⟶ X'} {q : Y ⟶ Y} {q' : Y' ⟶ Y'}

/-- Cutting down a pairing of `X'` with `X` inside `X' ⊗ (X ⊗ Y)` by idempotents. -/
theorem cut_partialEvaluation (hp : p ≫ p = p) (hp' : p' ≫ p' = p') (hq : q ≫ q = q)
    (e : X' ⊗ X ⟶ 𝟙_ C) :
    ((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv) ≫ (((p' ⊗ₘ p) ≫ e) ⊗ₘ q) ≫ 𝟙_ C ◁ q ≫ (λ_ Y).hom =
      ((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom) ≫ q := by
  rw [← tensorHom_comp_whiskerRight]
  simp only [Category.assoc, ← associator_inv_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom, hp, hp', hq, leftUnitor_naturality]

/-- A pairing inside a tensor product that is cut down by an idempotent of the remaining factor is
cut down on the other side, too. -/
theorem cut_partialEvaluation_comp (hq : q ≫ q = q) (e : X' ⊗ X ⟶ 𝟙_ C) :
    ((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom) ≫ q =
      (p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom := by
  have h : (p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv ≫ (X' ⊗ X) ◁ q =
      (p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerLeft, hq,
      associator_inv_naturality]
  simp only [Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc]
  rw [reassoc_of% h]

/-- Two nested pairings that are cut down by idempotents one after the other are cut down as a
whole. -/
theorem cut_evaluation (hp : p ≫ p = p) (hp' : p' ≫ p' = p') (hq : q ≫ q = q)
    (hq' : q' ≫ q' = q') (e : X' ⊗ X ⟶ 𝟙_ C) (e' : Y' ⊗ Y ⟶ 𝟙_ C) :
    (((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) ≫ (α_ Y' X' (X ⊗ Y)).hom) ≫
        (q' ⊗ₘ (((p' ⊗ₘ (p ⊗ₘ q)) ≫ (α_ X' X Y).inv) ≫
          (((p' ⊗ₘ p) ≫ e) ⊗ₘ q) ≫ 𝟙_ C ◁ q ≫ (λ_ Y).hom)) ≫ (q' ⊗ₘ q) ≫ e' =
      ((q' ⊗ₘ p') ⊗ₘ (p ⊗ₘ q)) ≫ (α_ Y' X' (X ⊗ Y)).hom ≫
        Y' ◁ ((α_ X' X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom) ≫ e' := by
  rw [cut_partialEvaluation hp hp' hq, cut_partialEvaluation_comp hq,
    tensorHom_comp_tensorHom_assoc, hq', cut_partialEvaluation_comp hq,
    ← tensorHom_comp_whiskerLeft, associator_naturality, associator_naturality_assoc]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, hp, hp',
    hq, hq']

end Tensor

attribute [local instance] Karoubi.rightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- In the idempotent completion, the evaluation of the tensor product of two objects with the
tensor product of their duals is that of `C` cut down by the idempotents. -/
theorem karoubi_tensor_evaluation (P Q : Karoubi C) :
    (ε_ (P ⊗ Q) ((Qᘁ : Karoubi C) ⊗ (Pᘁ : Karoubi C))).f =
      ((rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫
        ε_ (P.X ⊗ Q.X) ((Q.Xᘁ : C) ⊗ (P.Xᘁ : C)) := by
  rw [tensor_evaluation_eq, tensor_evaluation_eq (C := C)]
  exact cut_evaluation P.idem (Karoubi.rightAdjointMate_idem P.idem) Q.idem
    (Karoubi.rightAdjointMate_idem Q.idem) _ _

/-- The comparison `Yᘁ ⊗ Xᘁ ⟶ (X ⊗ Y)ᘁ` is natural. -/
theorem tensorHom_rightDualTensorIso_inv {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B') :
    (rightAdjointMate g ⊗ₘ rightAdjointMate f) ≫ (rightDualTensorIso A A').inv =
      (rightDualTensorIso B B').inv ≫ rightAdjointMate (f ⊗ₘ g) := by
  rw [tensorHom_def, Category.assoc, whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv,
    reassoc_of% (rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv g B),
    ← comp_rightAdjointMate, ← tensorHom_def]

/-- In the idempotent completion, the comparison `Qᘁ ⊗ Pᘁ ⟶ (P ⊗ Q)ᘁ` is that of `C` cut down by
the idempotents. -/
theorem karoubi_rightDualTensorIso_inv (P Q : Karoubi C) :
    (rightDualTensorIso P Q).inv.f =
      (rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫ (rightDualTensorIso P.X Q.X).inv := by
  have hP := Karoubi.rightAdjointMate_idem P.idem
  have hQ := Karoubi.rightAdjointMate_idem Q.idem
  have hn := tensorHom_rightDualTensorIso_inv P.p Q.p
  let J : (Qᘁ : Karoubi C) ⊗ (Pᘁ : Karoubi C) ⟶ ((P ⊗ Q)ᘁ : Karoubi C) :=
    { f := (rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫ (rightDualTensorIso P.X Q.X).inv
      comm := by
        change (rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫
          ((rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫ (rightDualTensorIso P.X Q.X).inv) ≫
            rightAdjointMate (P.p ⊗ₘ Q.p) =
          (rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫ (rightDualTensorIso P.X Q.X).inv
        rw [Category.assoc, ← hn, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
          hP, hQ, hP, hQ] }
  suffices h : (rightDualTensorIso P Q).inv = J from congrArg Karoubi.Hom.f h
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := P ⊗ Q)
  refine (Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
    (ExactPairing.tensor (X₁ := P) (X₂ := Q) (Y₁ := Pᘁ) (Y₂ := Qᘁ)) HasRightDual.exact).trans ?_
  apply Karoubi.Hom.ext
  rw [karoubi_tensor_evaluation]
  change _ = (((rightAdjointMate Q.p ⊗ₘ rightAdjointMate P.p) ≫
    (rightDualTensorIso P.X Q.X).inv) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫
      (rightAdjointMate (P.p ⊗ₘ Q.p) ⊗ₘ (P.p ⊗ₘ Q.p)) ≫ ε_ (P.X ⊗ Q.X) ((P.X ⊗ Q.X)ᘁ : C)
  rw [tensorHom_comp_tensorHom_assoc, Category.assoc, ← hn, tensorHom_comp_tensorHom_assoc, hP,
    hQ, tensorHom_comp_tensorHom, P.idem, Q.idem,
    ← Pivotal.RigidDuals.rightDualIso_hom_whiskerRight_evaluation
      (ExactPairing.tensor (X₁ := P.X) (X₂ := Q.X) (Y₁ := P.Xᘁ) (Y₂ := Q.Xᘁ)) HasRightDual.exact,
    tensorHom_comp_whiskerRight_assoc]
  rfl

end Published.TensorCategory
