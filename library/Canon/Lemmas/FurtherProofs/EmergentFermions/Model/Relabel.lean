import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Associator

/-!
# Fermion deloopings along homomorphisms of groups

A homomorphism of groups that keeps the central involution gives a strict functor between the
deloopings of a fermion. It keeps the objects of the braided category.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.relabel`: the functor.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.isEquivalence_mapFunctor_relabel`: it is an
  equivalence on 1-morphisms, if the homomorphism is injective.
-/

universe w' w v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {K : Type w} [Group K]
  {c : CentralInvolution K} {K' : Type w'} [Group K'] {c' : CentralInvolution K'}

theorem CentralInvolution.map_shift (φ : K →* K') (hφ : φ c.elt = c'.elt) (e : ZMod 2) (k : K) :
    φ (c.shift e k) = c'.shift e (φ k) := by
  obtain rfl | rfl := bit_cases e <;> simp [hφ]

namespace FermionDelooping

open StepDelooping

/-- The functor of a homomorphism of groups that keeps the central involution. -/
def relabel (F : FermionLines M) (φ : K →* K') (hφ : φ c.elt = c'.elt) :
    Pseudofunctor (FermionDelooping F c) (FermionDelooping F c') where
  obj k := ⟨φ k.elt⟩
  map f := (⟨Hom.obj f, (Hom.isStep f).imp id fun ⟨e, he, h⟩ =>
    ⟨e, he, (congrArg φ h).trans (CentralInvolution.map_shift φ hφ _ _)⟩⟩ : Hom _ _)
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := by
    change (α_ (Hom.obj f) (Hom.obj g) (Hom.obj h)).hom = 𝟙 ((Hom.obj f ⊗ Hom.obj g) ⊗ Hom.obj h) ≫
      𝟙 (Hom.obj f ⊗ Hom.obj g) ▷ Hom.obj h ≫ (α_ (Hom.obj f) (Hom.obj g) (Hom.obj h)).hom ≫
        Hom.obj f ◁ 𝟙 (Hom.obj g ⊗ Hom.obj h) ≫ 𝟙 (Hom.obj f ⊗ (Hom.obj g ⊗ Hom.obj h))
    simp
  map₂_left_unitor f := by
    change (λ_ (Hom.obj f)).hom =
      𝟙 (𝟙_ M ⊗ Hom.obj f) ≫ 𝟙 (𝟙_ M) ▷ Hom.obj f ≫ (λ_ (Hom.obj f)).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ (Hom.obj f)).hom =
      𝟙 (Hom.obj f ⊗ 𝟙_ M) ≫ Hom.obj f ◁ 𝟙 (𝟙_ M) ≫ (ρ_ (Hom.obj f)).hom
    simp

variable {F : FermionLines M} {φ : K →* K'} {hφ : φ c.elt = c'.elt}

/-- The functor of an injective homomorphism is an equivalence on 1-morphisms. -/
theorem isEquivalence_mapFunctor_relabel (h : Function.Injective φ) (x y : FermionDelooping F c) :
    ((relabel F φ hφ).mapFunctor x y).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun η => ⟨η, rfl⟩⟩
  essSurj := ⟨fun g => ⟨(⟨Hom.obj g, (Hom.isStep g).imp id fun ⟨e, he, hg⟩ =>
    ⟨e, he, h (hg.trans (CentralInvolution.map_shift φ hφ _ _).symm)⟩⟩ : Hom _ _), ⟨Iso.refl _⟩⟩⟩

end FermionDelooping

end FurtherProofs.EmergentFermions
