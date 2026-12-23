import Canon.Lemmas.TensorCat.GCrossed.TwistedHalfBraiding
import Canon.Published2.TwistedHalfBraiding

/-!
# Twisted half-braidings

The proofs on braided `G`-crossed categories use natural families of isomorphisms that move an
object `X` past every other object `Y`, apply a functor `T` to `Y` and respect tensor products.
Officially such a family is a half-braiding on `X` twisted by `T`; it need not be invertible, and
there is a condition for the unit object. For invertible families this condition follows from the
one for tensor products.

## Main results

* `Published2.Links.GCrossed.isTwistedHalfBraiding_iff`: the families of the proofs are the
  invertible twisted half-braidings.
-/

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

universe v u

namespace Published2.Links.GCrossed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Twisted half-braidings.** For every comonoidal endofunctor `T`, every object `X` and every
family `β` of morphisms `X ⊗ Y ⟶ T Y ⊗ X`: the family is a twisted half-braiding in the sense of the
proofs exactly when it is an invertible official one. -/
theorem isTwistedHalfBraiding_iff {X : C} {T : C ⥤ C} [T.OplaxMonoidal]
    {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X} :
    TensorCat.IsTwistedHalfBraiding X T β ↔
      ∃ σ : tensorLeft X ⟶ T ⋙ tensorRight X,
        IsIso σ ∧ Published2.IsTwistedHalfBraiding T σ ∧ σ.app = β := by
  constructor
  · rintro ⟨hi, hn, ht⟩
    let σ : tensorLeft X ⟶ T ⋙ tensorRight X := ⟨β, fun _ _ f => hn f⟩
    have (Y : C) : IsIso (σ.app Y) := hi Y
    have ht' (Y Z : C) : β (Y ⊗ Z) ≫ δ T Y Z ▷ X =
        (α_ X Y Z).inv ≫ β Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ β Z ≫
          (α_ (T.obj Y) (T.obj Z) X).inv := by
      rw [← cancel_mono (α_ (T.obj Y) (T.obj Z) X).hom, ← cancel_epi (α_ X Y Z).hom]
      simpa using ht Y Z
    refine ⟨σ, NatIso.isIso_of_isIso_app σ, ⟨?_, ht'⟩, rfl⟩
    have h1 : (β (𝟙_ C) ≫ η T ▷ X ≫ (λ_ X).hom) ▷ 𝟙_ C ≫ β (𝟙_ C) =
        (ρ_ X).hom ▷ 𝟙_ C ≫ β (𝟙_ C) := by
      calc (β (𝟙_ C) ≫ η T ▷ X ≫ (λ_ X).hom) ▷ 𝟙_ C ≫ β (𝟙_ C)
          = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (β (𝟙_ C ⊗ 𝟙_ C) ≫ δ T (𝟙_ C) (𝟙_ C) ▷ X) ≫
              (η T ▷ T.obj (𝟙_ C) ≫ (λ_ (T.obj (𝟙_ C))).hom) ▷ X := by
            rw [ht']
            simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
            have e : T.obj (𝟙_ C) ◁ β (𝟙_ C) ≫ (α_ (T.obj (𝟙_ C)) (T.obj (𝟙_ C)) X).inv ≫
                (η T ▷ T.obj (𝟙_ C)) ▷ X ≫ (λ_ (T.obj (𝟙_ C))).hom ▷ X =
                  η T ▷ (X ⊗ 𝟙_ C) ≫ (λ_ (X ⊗ 𝟙_ C)).hom ≫ β (𝟙_ C) := by
              rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
              monoidal
            rw [e]
            monoidal
        _ = (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ β (𝟙_ C ⊗ 𝟙_ C) ≫ T.map (λ_ (𝟙_ C)).hom ▷ X := by
            rw [Category.assoc, ← comp_whiskerRight, left_unitality_hom]
        _ = (ρ_ X).hom ▷ 𝟙_ C ≫ β (𝟙_ C) := by
            rw [← hn, ← Category.assoc, MonoidalCategory.triangle]
    rw [cancel_mono, whiskerRight_iff] at h1
    rw [Iso.eq_comp_inv, Category.assoc]
    exact h1
  · rintro ⟨σ, hσ, h, rfl⟩
    refine ⟨fun Y => inferInstance, fun f => σ.naturality f, fun Y Z => ?_⟩
    have := h.tensor Y Z
    rw [reassoc_of% this]
    simp

end Published2.Links.GCrossed
