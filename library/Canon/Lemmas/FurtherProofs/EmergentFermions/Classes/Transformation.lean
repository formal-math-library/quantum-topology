/-
Transformations from one point in every class of objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PointExtension
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Transformations from points

Let the objects of a bicategory fall into classes, and let two pseudofunctors send the 1-morphisms
between different classes to zero. Transformations on the classes glue to one transformation. If
every object is a retract of the chosen point of its class and idempotent 2-morphisms split, then
transformations on the endomorphisms of the points are the restrictions of one transformation.

## Main results

* `FurtherProofs.EmergentFermions.glueTrans`: transformations on the classes glue.
* `FurtherProofs.EmergentFermions.exists_trans_of_points`: transformations from points.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {Γ : Type*} {cls : M → Γ} {R : Γ → M}

section Glue

variable {F F' : M ⥤ᵖ D} (θ : ∀ γ, ClassPart.functor cls γ F ⟶ ClassPart.functor cls γ F')
  (h₀ : ∀ {X Y : M} (f : X ⟶ Y), cls X ≠ cls Y → ∀ {T : D} (g : F.obj Y ⟶ T),
    IsZero (F.map f ≫ g))
  (h₀' : ∀ {X Y : M} (f : X ⟶ Y), cls X ≠ cls Y → ∀ {T : D} (g : T ⟶ F'.obj X),
    IsZero (g ≫ F'.map f))
  {γ δ ε : Γ} {X Y Z : M}

open Classical in
/-- The squares of transformations on the classes, and zero between different classes. -/
def glueSquare (hX : cls X = γ) (hY : cls Y = δ) (f : X ⟶ Y) :
    F.map f ≫ (θ δ).app ⟨Y, hY⟩ ≅ (θ γ).app ⟨X, hX⟩ ≫ F'.map f :=
  if h : γ = δ then by
    subst h
    exact (θ γ).naturality (a := ⟨X, hX⟩) (b := ⟨Y, hY⟩) f
  else (h₀ f (by rwa [hX, hY]) _).iso (h₀' f (by rwa [hX, hY]) _)

theorem glueSquare_self (hX : cls X = γ) (hY : cls Y = γ) (f : X ⟶ Y) :
    glueSquare θ h₀ h₀' hX hY f = (θ γ).naturality (a := ⟨X, hX⟩) (b := ⟨Y, hY⟩) f :=
  dif_pos rfl

theorem glueSquare_naturality (hX : cls X = γ) (hY : cls Y = δ) {f g : X ⟶ Y} (η : f ⟶ g) :
    F.map₂ η ▷ (θ δ).app ⟨Y, hY⟩ ≫ (glueSquare θ h₀ h₀' hX hY g).hom =
      (glueSquare θ h₀ h₀' hX hY f).hom ≫ (θ γ).app ⟨X, hX⟩ ◁ F'.map₂ η := by
  by_cases h : γ = δ
  · subst h
    rw [glueSquare_self, glueSquare_self]
    exact (θ γ).naturality_naturality (a := ⟨X, hX⟩) (b := ⟨Y, hY⟩) η
  · exact (h₀ f (by rwa [hX, hY]) _).eq_of_src _ _

theorem glueSquare_comp (hX : cls X = γ) (hY : cls Y = δ) (hZ : cls Z = ε) (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (glueSquare θ h₀ h₀' hX hZ (f ≫ g)).hom ≫ (θ γ).app ⟨X, hX⟩ ◁ (F'.mapComp f g).hom =
      (F.mapComp f g).hom ▷ (θ ε).app ⟨Z, hZ⟩ ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (glueSquare θ h₀ h₀' hY hZ g).hom ≫ (α_ _ _ _).inv ≫
          (glueSquare θ h₀ h₀' hX hY f).hom ▷ F'.map g ≫ (α_ _ _ _).hom := by
  by_cases h : γ = δ
  · by_cases h' : δ = ε
    · subst h h'
      rw [glueSquare_self, glueSquare_self, glueSquare_self]
      exact (θ γ).naturality_comp (a := ⟨X, hX⟩) (b := ⟨Y, hY⟩) (c := ⟨Z, hZ⟩) f g
    · exact (h₀ (f ≫ g) (by rwa [hX, hZ, h]) _).eq_of_src _ _
  · exact ((h₀ f (by rwa [hX, hY]) (F.map g ≫ (θ ε).app ⟨Z, hZ⟩)).of_iso
      (whiskerRightIso (F.mapComp f g) _ ≪≫ α_ _ _ _)).eq_of_src _ _

/-- **Transformations on the classes as one transformation.** -/
def glueTrans : F ⟶ F' where
  app X := (θ (cls X)).app ⟨X, rfl⟩
  naturality f := glueSquare θ h₀ h₀' rfl rfl f
  naturality_naturality η := glueSquare_naturality θ h₀ h₀' rfl rfl η
  naturality_id X := by
    rw [glueSquare_self]
    exact (θ (cls X)).naturality_id ⟨X, rfl⟩
  naturality_comp f g := glueSquare_comp θ h₀ h₀' rfl rfl rfl f g

end Glue

/-- A transformation on the endomorphisms of an object, on those of the object in its class. -/
def ClassPart.pointTrans {F F' : M ⥤ᵖ D} {X : M} (t : PointTrans X F F') {γ : Γ} (hX : cls X = γ) :
    PointTrans (⟨X, hX⟩ : ClassPart cls γ) (functor cls γ F) (functor cls γ F') where
  app := t.app
  naturality c := t.naturality c
  naturality_naturality η := t.naturality_naturality η
  naturality_comp c d := t.naturality_comp c d

/-- **Transformations from one point in every class.** -/
theorem exists_trans_of_points {F F' : M ⥤ᵖ D} (hR : ∀ γ, cls (R γ) = γ)
    (r : ∀ X, PointRetraction (R (cls X)) X)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b))
    (h₀ : ∀ {X Y : M} (f : X ⟶ Y), cls X ≠ cls Y → ∀ {T : D} (g : F.obj Y ⟶ T),
      IsZero (F.map f ≫ g))
    (h₀' : ∀ {X Y : M} (f : X ⟶ Y), cls X ≠ cls Y → ∀ {T : D} (g : T ⟶ F'.obj X),
      IsZero (g ≫ F'.map f))
    (t : ∀ γ, PointTrans (R γ) F F') :
    ∃ (θ : F ⟶ F') (e : ∀ γ, θ.app (R γ) ≅ (t γ).app), ∀ γ (c : R γ ⟶ R γ),
      F.map c ◁ (e γ).hom ≫ ((t γ).naturality c).hom =
        (θ.naturality c).hom ≫ (e γ).hom ▷ F'.map c := by
  let T (γ : Γ) := ClassPart.pointTrans (t γ) (hR γ)
  let θ (γ : Γ) := (T γ).extend (ClassPart.retraction hR r) hD
  have key (γ δ : Γ) (h : cls (R γ) = δ) : ∃ e : (θ δ).app ⟨R γ, h⟩ ≅ (t γ).app,
      ∀ c : R γ ⟶ R γ, F.map c ◁ e.hom ≫ ((t γ).naturality c).hom =
        (glueSquare θ h₀ h₀' h h c).hom ≫ e.hom ▷ F'.map c := by
    obtain rfl : γ = δ := (hR γ).symm.trans h
    refine ⟨componentSelfIso (T γ) (ClassPart.retraction hR r) hD, fun c => ?_⟩
    rw [glueSquare_self]
    exact componentSelfIso_naturality (T γ) (ClassPart.retraction hR r) hD c
  choose e he using fun γ => key γ _ rfl
  exact ⟨glueTrans θ h₀ h₀', e, he⟩

end FurtherProofs.EmergentFermions

end
