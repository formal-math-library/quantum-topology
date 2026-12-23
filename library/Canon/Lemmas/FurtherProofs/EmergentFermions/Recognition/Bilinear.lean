import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Linear

/-!
# Pseudofunctors linear in two variables

The tensor product of a linear monoidal 2-category and that of the delooping of a fermion are linear
in both variables on 2-morphisms. This persists when linear pseudofunctors are applied before or
after them.

## Main definitions and results

* `FurtherProofs.EmergentFermions.IsBilinear`: pseudofunctors linear in two variables.
* `FurtherProofs.EmergentFermions.IsBilinear.prod_comp`,
  `FurtherProofs.EmergentFermions.IsBilinear.comp`
* `FurtherProofs.EmergentFermions.isBilinear_tensor`,
  `FurtherProofs.EmergentFermions.StepDelooping.isBilinear_tensor`
-/

universe w w₁ w₂ w₃ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable (k : Type w) [Field k] {A : Type u₁} [Bicategory.{w₁, v₁} A]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {E : Type u₃} [Bicategory.{w₃, v₃} E] [∀ a b : E, Preadditive (a ⟶ b)]
  [∀ a b : E, Linear k (a ⟶ b)]

/-- A pseudofunctor of two variables is linear in each of them on 2-morphisms. -/
def IsBilinear (G : A × A ⥤ᵖ D) : Prop :=
  ∀ {x x' y y' : A} (f f' : x ⟶ x') (g g' : y ⟶ y'),
    ∃ B : (f ⟶ f') →ₗ[k] (g ⟶ g') →ₗ[k] (G.map (f ×ₘ g) ⟶ G.map (f' ×ₘ g')),
      ∀ η θ, B η θ = G.map₂ (η ×ₘ θ)

variable {k}

/-- The action of a linear pseudofunctor on 2-morphisms. -/
def mapLinear (P : A ⥤ᵖ D) [P.LocallyLinear k] {x y : A} (f g : x ⟶ y) :
    (f ⟶ g) →ₗ[k] (P.map f ⟶ P.map g) where
  toFun η := P.map₂ η
  map_add' := Pseudofunctor.LocallyLinear.map₂_add (k := k)
  map_smul' := Pseudofunctor.LocallyLinear.map₂_smul

/-- Linear pseudofunctors applied to both variables. -/
theorem IsBilinear.prod_comp {G : D × D ⥤ᵖ E} (hG : IsBilinear k G) (P : A ⥤ᵖ D)
    [P.LocallyLinear k] : IsBilinear k ((P.prod P).comp G) := fun f f' g g' =>
  let ⟨B, hB⟩ := hG (P.map f) (P.map f') (P.map g) (P.map g')
  ⟨B.compl₁₂ (mapLinear P f f') (mapLinear P g g'), fun η θ => hB (P.map₂ η) (P.map₂ θ)⟩

/-- A linear pseudofunctor applied to the value. -/
theorem IsBilinear.comp {G : A × A ⥤ᵖ D} (hG : IsBilinear k G) (P : D ⥤ᵖ E) [P.LocallyLinear k] :
    IsBilinear k (G.comp P) := fun f f' g g' =>
  let ⟨B, hB⟩ := hG f f' g g'
  ⟨B.compr₂ (mapLinear P _ _), fun η θ => congrArg P.map₂ (hB η θ)⟩

/-- The tensor product of a linear monoidal 2-category. -/
theorem isBilinear_tensor {MD : MonoidalBicategory D} (hD : MD.IsLinear k) :
    IsBilinear k MD.tensor := fun f f' g g' =>
  ⟨LinearMap.mk₂ k (fun η θ => MD.tensorHom₂ η θ)
    (fun η η' θ => by simpa using hD.map₂_add_smul_left η η' θ 1)
    (fun r η θ => hD.map₂_smul_left r η θ)
    (fun η θ θ' => by simpa using hD.map₂_add_smul_right η θ θ' 1)
    (fun r η θ => hD.map₂_smul_right r η θ), fun _ _ => rfl⟩

/-- The tensor product of the delooping of a fermion. -/
theorem StepDelooping.isBilinear_tensor {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M]
    [MonoidalCategory M] [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]
    {K : Type w} [Monoid K] (R : StepRelation M K) : IsBilinear ℂ (StepDelooping.tensor R) :=
  fun f f' g g' =>
  ⟨LinearMap.mk₂ ℂ (fun η θ => (StepDelooping.tensor R).map₂ (η ×ₘ θ))
    (fun η η' θ => MonoidalPreadditive.add_tensor (C := M) η η' θ)
    (fun r η θ => by
      change MonoidalCategory.tensorHom (C := M) (r • η) θ =
        r • MonoidalCategory.tensorHom (C := M) η θ
      simp [MonoidalCategory.tensorHom_def])
    (fun η θ θ' => MonoidalPreadditive.tensor_add (C := M) η θ θ')
    (fun r η θ => by
      change MonoidalCategory.tensorHom (C := M) η (r • θ) =
        r • MonoidalCategory.tensorHom (C := M) η θ
      simp [MonoidalCategory.tensorHom_def]), fun _ _ => rfl⟩

end FurtherProofs.EmergentFermions
