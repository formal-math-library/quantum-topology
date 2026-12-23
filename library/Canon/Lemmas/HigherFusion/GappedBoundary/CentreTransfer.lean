/-
Half-braidings recognised through a monoidal equivalence.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.CentreFromAction

/-!
# Half-braidings through a monoidal functor

Let `L` be a fully faithful monoidal functor and `ξ` an object isomorphic to `L z`, crossing the
images `L d` by `c d`, such that the crossing read at `z` is, up to an automorphism of `z`, the
inverse of a half-braiding `γ`. If `ξ` is isomorphic to the image `L a` of an object with a
half-braiding `β` so that the crossing is the image of `β`, then `z` and `a` are isomorphic by a
morphism that commutes with the half-braidings.

* `HigherFusion.exists_iso_of_crossings`: the statement.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace HigherFusion

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal] [L.Full] [L.Faithful]

/-- **An object is recognised with its half-braiding through the crossings of its image.** -/
theorem exists_iso_of_crossings {z a : C} {ξ : D} (u : L.obj z ≅ ξ) (j : L.obj a ≅ ξ)
    (γ : ∀ d, z ⊗ d ≅ d ⊗ z) (β : ∀ d, a ⊗ d ≅ d ⊗ a) (c : ∀ d, L.obj d ⊗ ξ ≅ ξ ⊗ L.obj d)
    (hj : ∀ d, j.hom ▷ L.obj d ≫ (c d).inv = (imageCross L (β d)).hom ≫ L.obj d ◁ j.hom)
    (l : ∀ d, d ⊗ z ⟶ z ⊗ d)
    (hl : ∀ d, L.map (l d) =
      δ L d z ≫ L.obj d ◁ u.hom ≫ (c d).hom ≫ u.inv ▷ L.obj d ≫ μ L z d)
    (θ : z ≅ z) (hθ : ∀ d, l d ≫ θ.hom ▷ d = d ◁ θ.hom ≫ (γ d).inv) :
    ∃ k : z ≅ a, ∀ d, k.hom ▷ d ≫ (β d).hom = (γ d).hom ≫ d ◁ k.hom := by
  let k₀ := L.preimageIso (u ≪≫ j.symm)
  -- the crossing is the image of `β`
  have hβ : ∀ d, l d ≫ k₀.hom ▷ d ≫ (β d).hom = d ◁ k₀.hom := fun d => by
    have h : j.inv ▷ L.obj d ≫ (imageCross L (β d)).hom = (c d).inv ≫ L.obj d ◁ j.inv := by
      rw [← cancel_epi (j.hom ▷ L.obj d), hom_inv_whiskerRight_assoc, reassoc_of% (hj d),
        whiskerLeft_hom_inv, Category.comp_id]
    apply L.map_injective
    rw [L.map_comp, L.map_comp, hl, Functor.Monoidal.map_whiskerRight,
      Functor.Monoidal.map_whiskerLeft]
    simp only [k₀, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
      comp_whiskerRight, Category.assoc, Functor.Monoidal.μ_δ_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_comp]
    have e : μ L a d ≫ L.map (β d).hom = (imageCross L (β d)).hom ≫ μ L d a :=
      (imageCross_μ L (β d)).symm
    rw [e, reassoc_of% h, Iso.hom_inv_id_assoc]
  refine ⟨θ.symm ≪≫ k₀, fun d => ?_⟩
  have hγ : (γ d).hom ≫ d ◁ θ.inv ≫ l d = θ.inv ▷ d := by
    rw [← cancel_mono (θ.hom ▷ d), Category.assoc, Category.assoc, hθ,
      whiskerLeft_inv_hom_assoc, Iso.hom_inv_id, inv_hom_whiskerRight]
  rw [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, ← hγ]
  simp only [Category.assoc, hβ, whiskerLeft_comp]

end HigherFusion
