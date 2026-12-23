import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.DeligneDerivation

/-!
# Derivations of the identity functor and derivations of a fibre functor

A derivation of the identity of a monoidal category is a natural endomorphism `δ` of the identity
functor with `δ (X ⊗ Y) = δ X ⊗ 1 + 1 ⊗ δ Y` (`Canon.IsDerivation`).  Officially, derivations are
natural endomorphisms of a monoidal functor `ω` to modules that kill the unit and obey the Leibniz
rule on elements (`Functor.IsMonoidalDerivation`).  A monoidal functor `ω` turns `δ` into the
endomorphism `ω δ` of `ω`.

## Main results

* `isDerivation_iff`: for `ω` additive and faithful, `δ` is a derivation exactly when `ω δ` is one.
* `existsUnique_isDerivation`: the derivations of `ω` of this form are those whose components are
  images of morphisms, and then `δ` is unique.
* `isDerivation_iff_id`: for the identity of the category of modules the two notions agree.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.Links.MonoidalDerivation

universe u v w

variable {A : Type w} [Category.{v} A] [MonoidalCategory A] [Preadditive A]

/-- A derivation of the identity functor vanishes at the unit object. -/
theorem app_unit_eq_zero {δ : 𝟭 A ⟶ 𝟭 A} (h : Canon.IsDerivation δ) :
    Canon.endApp δ (𝟙_ A) = 0 := by
  have h₁ : Canon.endApp δ (𝟙_ A ⊗ 𝟙_ A) ≫ (λ_ (𝟙_ A)).hom =
      (λ_ (𝟙_ A)).hom ≫ Canon.endApp δ (𝟙_ A) := (δ.naturality (λ_ (𝟙_ A)).hom).symm
  have h₂ : Canon.endApp δ (𝟙_ A) ▷ 𝟙_ A ≫ (λ_ (𝟙_ A)).hom =
      (λ_ (𝟙_ A)).hom ≫ Canon.endApp δ (𝟙_ A) := by
    rw [unitors_equal]
    exact rightUnitor_naturality _
  rw [h, Preadditive.add_comp, h₂, leftUnitor_naturality, add_eq_left] at h₁
  exact (cancel_epi (λ_ (𝟙_ A)).hom).1 (h₁.trans Limits.comp_zero.symm)

variable {k : Type u} [CommRing k] (ω : A ⥤ ModuleCat.{u} k)

/-- The endomorphism `ω δ` of a functor `ω` given by an endomorphism `δ` of the identity. -/
def onFunctor (δ : 𝟭 A ⟶ 𝟭 A) : ω ⟶ ω where
  app X := ω.map (δ.app X)
  naturality X Y f := by
    rw [← ω.map_comp, ← ω.map_comp]
    exact congrArg ω.map (δ.naturality f)

variable [ω.Monoidal] [ω.Additive]

/-- A monoidal functor turns the endomorphism `g ⊗ 1 + 1 ⊗ g'` of a tensor product into one that
obeys the Leibniz rule on elements. -/
theorem map_leibniz {X Y : A} (g : X ⟶ X) (g' : Y ⟶ Y) (x : ω.obj X) (y : ω.obj Y) :
    (ω.map (g ▷ Y + X ◁ g')).hom ((Functor.LaxMonoidal.μ ω X Y).hom (x ⊗ₜ[k] y)) =
      (Functor.LaxMonoidal.μ ω X Y).hom ((ω.map g).hom x ⊗ₜ[k] y) +
        (Functor.LaxMonoidal.μ ω X Y).hom (x ⊗ₜ[k] (ω.map g').hom y) := by
  rw [ω.map_add, ModuleCat.hom_add, LinearMap.add_apply]
  congr 1
  · exact (ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural_left ω g Y) (x ⊗ₜ[k] y)).symm
  · exact (ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural_right ω X g') (x ⊗ₜ[k] y)).symm

/-- A natural endomorphism `δ` of the identity functor is a derivation in the sense of the proofs
exactly when `ω δ` is an official monoidal derivation of `ω`, for every additive, faithful and
monoidal functor `ω` to modules. -/
theorem isDerivation_iff [ω.Faithful] (δ : 𝟭 A ⟶ 𝟭 A) :
    Canon.IsDerivation δ ↔ ω.IsMonoidalDerivation (onFunctor ω δ) := by
  refine ⟨fun h => ⟨?_, fun X Y x y => ?_⟩, fun h X Y => ω.map_injective ?_⟩
  · change (ω.map (Canon.endApp δ (𝟙_ A))).hom _ = 0
    rw [app_unit_eq_zero h, ω.map_zero]
    rfl
  · change (ω.map (Canon.endApp δ (X ⊗ Y))).hom _ = _
    rw [h]
    exact map_leibniz ω _ _ x y
  · rw [← cancel_epi (Functor.LaxMonoidal.μ ω X Y)]
    refine ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
    exact (h.app_μ X Y x y).trans (map_leibniz ω (δ.app X) (δ.app Y) x y).symm

/-- The official monoidal derivations of `ω` whose components are images of morphisms are the
endomorphisms `ω δ` for exactly one derivation `δ` of the identity functor each. -/
theorem existsUnique_isDerivation [ω.Faithful] {c : ω ⟶ ω} (hc : ω.IsMonoidalDerivation c)
    (h : ∀ X, ∃ f : X ⟶ X, ω.map f = c.app X) :
    ∃! δ : 𝟭 A ⟶ 𝟭 A, Canon.IsDerivation δ ∧ onFunctor ω δ = c := by
  choose f hf using h
  let δ : 𝟭 A ⟶ 𝟭 A :=
    { app := f
      naturality := fun X Y g => ω.map_injective (by
        change ω.map (g ≫ f Y) = ω.map (f X ≫ g)
        rw [ω.map_comp, ω.map_comp, hf, hf, c.naturality]) }
  have hδ : onFunctor ω δ = c := NatTrans.ext (funext hf)
  refine ⟨δ, ⟨(isDerivation_iff ω δ).2 (hδ ▸ hc), hδ⟩, fun δ' h' => ?_⟩
  refine NatTrans.ext (funext fun X => ω.map_injective ?_)
  exact (congr_app h'.2 X).trans (hf X).symm

/-- For endomorphisms of the identity functor of the category of modules over a commutative ring,
the derivations of the proofs are the official monoidal derivations. -/
theorem isDerivation_iff_id (δ : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k)) :
    Canon.IsDerivation δ ↔ (𝟭 (ModuleCat.{u} k)).IsMonoidalDerivation δ :=
  isDerivation_iff (𝟭 (ModuleCat.{u} k)) δ

end Published2.Links.MonoidalDerivation
