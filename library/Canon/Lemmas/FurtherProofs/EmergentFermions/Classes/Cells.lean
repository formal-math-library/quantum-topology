/-
Invertible modifications from one point in every class of objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointExtension
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Natural cells from points

Let the objects of a bicategory fall into classes, every object being a retract of the chosen point
of its class. When the 1-morphisms between different classes go to zero, 2-isomorphisms at the
points that commute with their endomorphisms are members of one natural family.

## Main results

* `FurtherProofs.EmergentFermions.exists_isoFamily_of_points`: the statement.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {Γ : Type*} {cls : M → Γ} {R : Γ → M}

/-- **Invertible modifications from one point in every class.** -/
theorem exists_isoFamily_of_points {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} (hR : ∀ γ, cls (R γ) = γ)
    (r : ∀ X, PointRetraction (R (cls X)) X)
    (h₀ : ∀ {X Y : M} (f : X ⟶ Y), cls X ≠ cls Y → ∀ {T : D} (g : F.obj Y ⟶ T),
      IsZero (F.map f ≫ g))
    (e : ∀ γ, θ.app (R γ) ≅ θ'.app (R γ))
    (he : ∀ γ (c : R γ ⟶ R γ),
      F.map c ◁ (e γ).hom ≫ (θ'.naturality c).hom = (θ.naturality c).hom ≫ (e γ).hom ▷ F'.map c) :
    ∃ m : ∀ X, θ.app X ≅ θ'.app X,
      (∀ {X Y : M} (f : X ⟶ Y), F.map f ◁ (m Y).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (m X).hom ▷ F'.map f) ∧
      ∀ γ, m (R γ) = e γ := by
  have h (γ : Γ) : ∃ n : ∀ X, cls X = γ → (θ.app X ≅ θ'.app X), n (R γ) (hR γ) = e γ ∧
      ∀ {X Y : M} (hX : cls X = γ) (hY : cls Y = γ) (f : X ⟶ Y),
        F.map f ◁ (n Y hY).hom ≫ (θ'.naturality f).hom =
          (θ.naturality f).hom ≫ (n X hX).hom ▷ F'.map f := by
    obtain ⟨n, hn, hn'⟩ := exists_isoFamily_extending (θ := ClassPart.trans cls γ θ)
      (θ' := ClassPart.trans cls γ θ') (ClassPart.retraction hR r) (e γ) (he γ)
    exact ⟨fun X hX => n ⟨X, hX⟩, hn, fun hX hY f => hn' (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩) f⟩
  choose n hn hn' using h
  have h {γ : Γ} {X : M} (hX : cls X = γ) : n (cls X) X rfl = n γ X hX := by
    subst hX
    rfl
  refine ⟨fun X => n (cls X) X rfl, fun {X Y} f => ?_, fun γ => (h (hR γ)).trans (hn γ)⟩
  by_cases hf : cls X = cls Y
  · dsimp only
    rw [h hf]
    exact hn' (cls Y) hf rfl f
  · exact (h₀ f hf _).eq_of_src _ _

end FurtherProofs.EmergentFermions
