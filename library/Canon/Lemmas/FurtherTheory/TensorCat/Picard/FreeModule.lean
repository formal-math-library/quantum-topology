/-
Module functors out of the unit module category.
-/
import Canon.Lemmas.TensorCat.Picard.HomTransport

/-!
# Module functors from `C`

A module functor from a monoidal category to a module category over it is determined by the image
of the unit object.

* `FurtherTheory.FreeModule.exists_leftLinearIso_of_unit`: for linear functors over a monoidal
  category.
* `FurtherTheory.FreeModule.nonempty_iso_of_unit`: for module functors as bimodule functors.
-/

universe w v u v₁ u₁

namespace FurtherTheory.FreeModule

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

section General

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {N : Type u₁} [Category.{v₁} N]
  [MonoidalLeftAction A N] {F G : A ⥤ N} [F.LeftLinear A] [G.LeftLinear A]

attribute [local instance] selfLeftAction in
/-- A linear functor from a monoidal category is determined by the image of the unit object. -/
theorem exists_leftLinearIso_of_unit (e : F.obj (𝟙_ A) ≅ G.obj (𝟙_ A)) :
    ∃ φ : F ≅ G, ∀ a x : A, δₗ F a x ≫ a ⊴ₗ φ.hom.app x = φ.hom.app (a ⊗ x) ≫ δₗ G a x := by
  have hG (a x : A) : μₗ G a x ≫ δₗ G a x = 𝟙 _ := by simp
  let τ : F ⟶ G :=
    { app := fun x => F.map (ρ_ x).inv ≫ δₗ F x (𝟙_ A) ≫ x ⊴ₗ e.hom ≫ μₗ G x (𝟙_ A) ≫
        G.map (ρ_ x).hom
      naturality := fun {x y} f => by
        have h : F.map (f ▷ 𝟙_ A) ≫ δₗ F y (𝟙_ A) = δₗ F x (𝟙_ A) ≫ f ⊵ₗ F.obj (𝟙_ A) :=
          δₗ_naturality_left F f (𝟙_ A)
        have h' : f ⊵ₗ G.obj (𝟙_ A) ≫ μₗ G y (𝟙_ A) = μₗ G x (𝟙_ A) ≫ G.map (f ▷ 𝟙_ A) :=
          μₗ_naturality_left G f (𝟙_ A)
        rw [← F.map_comp_assoc, rightUnitor_inv_naturality, F.map_comp_assoc, reassoc_of% h,
          ← MonoidalLeftAction.action_exchange_assoc, reassoc_of% h', ← G.map_comp,
          rightUnitor_naturality, G.map_comp]
        simp }
  have (x : A) : IsIso (τ.app x) := by
    change IsIso (F.map (ρ_ x).inv ≫ δₗ F x (𝟙_ A) ≫ x ⊴ₗ e.hom ≫ μₗ G x (𝟙_ A) ≫
      G.map (ρ_ x).hom)
    infer_instance
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  refine ⟨asIso τ, fun a x => ?_⟩
  have h₁ : δₗ F a x ≫ a ⊴ₗ F.map (ρ_ x).inv = F.map (a ◁ (ρ_ x).inv) ≫ δₗ F a (x ⊗ 𝟙_ A) :=
    (δₗ_naturality_right F a (ρ_ x).inv).symm
  have h₂ : δₗ F (a ⊗ x) (𝟙_ A) ≫ (αₗ a x (F.obj (𝟙_ A))).hom =
      F.map (α_ a x (𝟙_ A)).hom ≫ δₗ F a (x ⊗ 𝟙_ A) ≫ a ⊴ₗ δₗ F x (𝟙_ A) :=
    δₗ_associativity F a x (𝟙_ A)
  have h₃ : μₗ G (a ⊗ x) (𝟙_ A) ≫ G.map (α_ a x (𝟙_ A)).hom =
      (αₗ a x (G.obj (𝟙_ A))).hom ≫ a ⊴ₗ μₗ G x (𝟙_ A) ≫ μₗ G a (x ⊗ 𝟙_ A) :=
    μₗ_associativity G a x (𝟙_ A)
  have h₄ : G.map (a ◁ (ρ_ x).hom) ≫ δₗ G a x = δₗ G a (x ⊗ 𝟙_ A) ≫ a ⊴ₗ G.map (ρ_ x).hom :=
    δₗ_naturality_right G a (ρ_ x).hom
  change δₗ F a x ≫ a ⊴ₗ (F.map (ρ_ x).inv ≫ δₗ F x (𝟙_ A) ≫ x ⊴ₗ e.hom ≫ μₗ G x (𝟙_ A) ≫
      G.map (ρ_ x).hom) = (F.map (ρ_ (a ⊗ x)).inv ≫ δₗ F (a ⊗ x) (𝟙_ A) ≫ (a ⊗ x) ⊴ₗ e.hom ≫
        μₗ G (a ⊗ x) (𝟙_ A) ≫ G.map (ρ_ (a ⊗ x)).hom) ≫ δₗ G a x
  have h₅ : (ρ_ (a ⊗ x)).hom = (α_ a x (𝟙_ A)).hom ≫ a ◁ (ρ_ x).hom := by simp
  have h₆ : a ◁ (ρ_ x).inv = (ρ_ (a ⊗ x)).inv ≫ (α_ a x (𝟙_ A)).hom := by simp
  simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h₁, h₆, F.map_comp_assoc, ← reassoc_of% h₂, h₅, G.map_comp, Category.assoc, h₄,
    reassoc_of% h₃, reassoc_of% hG]
  simp

end General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {M : SemisimpleModuleCat k C}

/-- A module functor from `C` is determined by the image of the unit object. -/
theorem nonempty_iso_of_unit {F G : (self C).toBimod ⟶ M.toBimod} (hF : IsModuleFunctor F)
    (hG : IsModuleFunctor G)
    (e : F.toFunctor.obj (𝟙_ C.carrier) ≅ G.toFunctor.obj (𝟙_ C.carrier)) : Nonempty (F ≅ G) := by
  let F' : C.carrier ⥤ M.carrier := F.toFunctor
  let G' : C.carrier ⥤ M.carrier := G.toFunctor
  let : F'.LeftLinear C.carrier := F.leftLinear
  let : G'.LeftLinear C.carrier := G.leftLinear
  obtain ⟨φ, h⟩ := exists_leftLinearIso_of_unit (F := F') (G := G') e
  exact nonempty_iso_of_leftLinearIso hF hG φ h

end FurtherTheory.FreeModule
