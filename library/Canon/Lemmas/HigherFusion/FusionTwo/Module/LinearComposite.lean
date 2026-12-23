import Canon.CategoryTheory.Bicategory.Linear.KLinear

/-!
# Composites of linear pseudofunctors

The identity and the composite of two linear pseudofunctors are linear.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory

namespace HigherFusion

variable (k : Type w) [Field k] {A : Type u₁} [Bicategory.{w₁, v₁} A]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {C : Type u₃} [Bicategory.{w₃, v₃} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]

/-- The identity pseudofunctor is linear. -/
theorem isLinear_id : (Pseudofunctor.id A).IsLinear k where
  additive _ _ := { map_add := rfl }
  linear _ _ := { map_smul := fun _ _ => rfl }

/-- The composite of two linear pseudofunctors is linear. -/
theorem isLinear_comp {F : A ⥤ᵖ B} {G : B ⥤ᵖ C} (hF : F.IsLinear k) (hG : G.IsLinear k) :
    (F.comp G).IsLinear k where
  additive a b := haveI := hF.additive a b; haveI := hG.additive (F.obj a) (F.obj b)
    { map_add := by
        intro f g η θ
        change G.map₂ (F.map₂ (η + θ)) = G.map₂ (F.map₂ η) + G.map₂ (F.map₂ θ)
        exact (congrArg G.map₂ ((F.mapFunctor a b).map_add (f := η) (g := θ))).trans
          (G.mapFunctor (F.obj a) (F.obj b)).map_add }
  linear a b := haveI := hF.linear a b; haveI := hG.linear (F.obj a) (F.obj b)
    { map_smul := fun η r => by
        change G.map₂ (F.map₂ (r • η)) = r • G.map₂ (F.map₂ η)
        exact (congrArg G.map₂ ((F.mapFunctor a b).map_smul r η)).trans
          ((G.mapFunctor (F.obj a) (F.obj b)).map_smul r _) }

end HigherFusion
