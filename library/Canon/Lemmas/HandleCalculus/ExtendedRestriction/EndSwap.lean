/-
The interchange of endomorphisms of the unit does not depend on the comparison of the unitors.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.EndUnit
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The interchange is independent of `θ : l ≅ r`

Two comparisons of the unitors of the unit differ by a 2-cell of the identity.  When the
endomorphisms of the unit have a faithful monoidal functor to a braided category, such a cell
commutes with every endomorphism, and so the interchange is the same for both comparisons.

## Main results

* `HandleCalculus.endSwap_eq`: the interchange does not depend on `θ`.
-/

universe w v u w' u'

open CategoryTheory
open scoped CategoryTheory.Prod

namespace HandleCalculus

variable {D : Type u'} [Category.{w'} D] [MonoidalCategory D] [BraidedCategory D]

section Central

open MonoidalCategory

variable {E : Type u} [Category.{w} E] [MonoidalCategory E]
  (Φ : E ⥤ D) [Φ.Monoidal] [Φ.Faithful]

include Φ in
/-- An endomorphism of the unit commutes with every object, as in a braided category. -/
theorem leftUnitor_conj_whiskerRight (x : 𝟙_ E ⟶ 𝟙_ E) (X : E) :
    (λ_ X).inv ≫ x ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ x ≫ (ρ_ X).hom := by
  apply Φ.map_injective
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_leftUnitor_inv,
    Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp_assoc]
  generalize Functor.LaxMonoidal.ε Φ ≫ Φ.map x ≫ Functor.OplaxMonoidal.η Φ = y
  rw [Iso.inv_comp_eq, ← braiding_leftUnitor (Φ.obj X),
    BraidedCategory.braiding_naturality_right_assoc]
  simp

end Central

open Bicategory

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  (Φ : EndMonoidal U.unit ⥤ D) [Φ.Monoidal] [Φ.Faithful]

include Φ in
/-- A 2-endomorphism of the right unitor passes through every cell `r ≫ g ⟶ t ≫ r`. -/
theorem whiskerRight_comp_eq (τ : U.rApp U.unit ⟶ U.rApp U.unit) (g : U.unit ⟶ U.unit)
    {t : S.tensorObj U.unit U.unit ⟶ S.tensorObj U.unit U.unit}
    (σ : U.rApp U.unit ≫ g ⟶ t ≫ U.rApp U.unit) :
    τ ▷ g ≫ σ = σ ≫ t ◁ τ := by
  obtain ⟨s, hs⟩ := (precompEquivalenceOfIso (U.rUnitIso U.unit).symm (U.rCounitIso U.unit)
    U.unit).functor.map_surjective ((ρ_ (U.rApp U.unit)).hom ≫ τ ≫ (ρ_ (U.rApp U.unit)).inv)
  have hs' : U.rApp U.unit ◁ s = (ρ_ _).hom ≫ τ ≫ (ρ_ _).inv := hs
  have hc : (λ_ g).inv ≫ s ▷ g ≫ (λ_ g).hom = (ρ_ g).inv ≫ g ◁ s ≫ (ρ_ g).hom :=
    leftUnitor_conj_whiskerRight Φ s g
  have hτ : τ = (ρ_ _).inv ≫ U.rApp U.unit ◁ s ≫ (ρ_ _).hom := by
    rw [hs']
    simp
  calc τ ▷ g ≫ σ = 𝟙 _ ⊗≫ U.rApp U.unit ◁ ((λ_ g).inv ≫ s ▷ g ≫ (λ_ g).hom) ⊗≫ σ := by
        rw [hτ]
        bicategory
    _ = 𝟙 _ ⊗≫ ((U.rApp U.unit ≫ g) ◁ s ≫ σ ▷ 𝟙 U.unit) ⊗≫ 𝟙 _ := by
        rw [hc]
        bicategory
    _ = 𝟙 _ ⊗≫ (σ ▷ 𝟙 U.unit ≫ (t ≫ U.rApp U.unit) ◁ s) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        rw [hτ]
        bicategory

include Φ in
/-- The interchange does not depend on the comparison `θ` of the unitors of the unit. -/
theorem endSwap_eq (θ θ' : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit) :
    U.endSwap θ f g = U.endSwap θ' f g := by
  have h : whiskerRightIso θ.symm g ≪≫ (U.lNat g).symm ≪≫
      whiskerLeftIso (S.tensorHom (𝟙 U.unit) g) θ =
      whiskerRightIso θ'.symm g ≪≫ (U.lNat g).symm ≪≫
        whiskerLeftIso (S.tensorHom (𝟙 U.unit) g) θ' := by
    refine Iso.ext ((cancel_epi (θ'.hom ▷ g)).1 ?_)
    have e := whiskerRight_comp_eq U Φ (θ.inv ≫ θ'.hom) g
      (θ.inv ▷ g ≫ (U.lNat g).inv ≫ S.tensorHom (𝟙 U.unit) g ◁ θ.hom)
    simpa [← cancel_epi (θ.hom ▷ g)] using e
  simp only [TensorUnit.endSwap, TensorUnit.endTensorLeftFirst,
    TensorUnit.endTensorRightFirst, h]

end HandleCalculus
