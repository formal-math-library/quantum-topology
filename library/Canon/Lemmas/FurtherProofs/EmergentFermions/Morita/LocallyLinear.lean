import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationModule

/-!
# Linear 2-categories along biequivalences

The spaces of 2-morphisms of the target of a linear biequivalence are finite-dimensional if those of
the source are. So module endofunctors form a linear 2-category as soon as a linear biequivalence
from a linear 2-category ends in them.

## Main results

* `FurtherProofs.EmergentFermions.locallyLinear_of_isBiequivalence`: the general statement.
* `FurtherProofs.EmergentFermions.locallyLinear_linearEnd_of_isBiequivalence`: for the linear
  endofunctors of a module 2-category.
-/

universe w w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] {B : Type u₀} [Bicategory.{w₀, v₀} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k B]

section General

variable {B' : Type u₁} [Bicategory.{w₁, v₁} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', CategoryTheory.Linear k (a ⟶ b)]

/-- **The target of a linear biequivalence is a linear 2-category** if its source is and
whiskering in the target is linear. -/
theorem locallyLinear_of_isBiequivalence {F : B ⥤ᵖ B'} (hF : F.IsBiequivalence)
    (hl : F.IsLinear k)
    (hladd : ∀ {a b c : B'} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h), f ◁ (η + θ) = f ◁ η + f ◁ θ)
    (hlsmul : ∀ {a b c : B'} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h),
      f ◁ (r • η) = r • (f ◁ η))
    (hradd : ∀ {a b c : B'} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
      (η + θ) ▷ h = η ▷ h + θ ▷ h)
    (hrsmul : ∀ {a b c : B'} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c),
      (r • η) ▷ h = r • (η ▷ h)) : LocallyLinear k B' := by
  refine ⟨fun x y => ⟨fun u v => ?_⟩, hladd, hlsmul, hradd, hrsmul⟩
  obtain ⟨a, ⟨i⟩⟩ := hF.1 x
  obtain ⟨b, ⟨j⟩⟩ := hF.1 y
  have := hF.2
  have hi : Bicategory.IsEquivalence i.inv := ⟨i.hom, ⟨i.counit.symm⟩, ⟨i.unit.symm⟩⟩
  have := hl.additive a b
  have := hl.linear a b
  obtain ⟨p, ⟨n⟩⟩ := F.exists_over hi u j.inv
  obtain ⟨q, ⟨m⟩⟩ := F.exists_over hi v j.inv
  have := (LocallyLinear.homFinite (k := k) a b).finiteDimensional_hom p q
  have hs (s t : p ⟶ q) : F.map₂ (s + t) = F.map₂ s + F.map₂ t := (F.mapFunctor a b).map_add
  have hr (r : k) (s : p ⟶ q) : F.map₂ (r • s) = r • F.map₂ s := (F.mapFunctor a b).map_smul r s
  let S : (p ⟶ q) →ₗ[k] (u ≫ j.inv ⟶ v ≫ j.inv) :=
    { toFun s := n.hom ≫ i.inv ◁ F.map₂ s ≫ m.inv
      map_add' s t := by simp [hs, hladd]
      map_smul' r s := by simp [hr, hlsmul] }
  let W : (u ⟶ v) →ₗ[k] (u ≫ j.inv ⟶ v ≫ j.inv) :=
    { toFun t := t ▷ j.inv
      map_add' s t := hradd s t _
      map_smul' r s := hrsmul r s _ }
  have : (precomp (F.obj b) i.inv).IsEquivalence :=
    (i.precompEquivalence (F.obj b)).isEquivalence_inverse
  have : (postcomp x j.inv).IsEquivalence := (j.postcompEquivalence x).isEquivalence_inverse
  have hS : Function.Surjective S := fun θ => by
    obtain ⟨s, hs⟩ := (F.mapFunctor a b ⋙ precomp (F.obj b) i.inv).map_surjective
      (n.inv ≫ θ ≫ m.hom)
    exact ⟨s, n.eq_inv_comp.1 (m.comp_inv_eq.2 (hs.trans (Category.assoc _ _ _).symm))⟩
  have hW : Function.Injective W := (postcomp x j.inv).map_injective
  have := Module.Finite.of_surjective S hS
  exact FiniteDimensional.of_injective W hW

end General

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [A.IsLinear k]

/-- **Linear module endofunctors form a linear 2-category** if a linear biequivalence from a linear
2-category ends in them. -/
theorem locallyLinear_linearEnd_of_isBiequivalence {F : B ⥤ᵖ LinearModuleEnd k A}
    (hF : F.IsBiequivalence) (hl : F.IsLinear k) : LocallyLinear k (LinearModuleEnd k A) :=
  locallyLinear_of_isBiequivalence hF hl
    (fun _ _ _ _ _ => InducedBicategory.hom₂_ext <| ModuleTwoFunctor.modification_ext fun _ =>
      LocallyLinear.whiskerLeft_add (k := k) _ _ _)
    (fun _ _ _ _ _ => InducedBicategory.hom₂_ext <| ModuleTwoFunctor.modification_ext fun _ =>
      LocallyLinear.whiskerLeft_smul (k := k) _ _ _)
    (fun _ _ _ => InducedBicategory.hom₂_ext <| ModuleTwoFunctor.modification_ext fun _ =>
      LocallyLinear.add_whiskerRight (k := k) _ _ _)
    (fun _ _ _ => InducedBicategory.hom₂_ext <| ModuleTwoFunctor.modification_ext fun _ =>
      LocallyLinear.smul_whiskerRight (k := k) _ _ _)

end FurtherProofs.EmergentFermions

end
