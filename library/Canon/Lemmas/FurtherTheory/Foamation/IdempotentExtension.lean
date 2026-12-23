/-
The 2-functor between idempotent completions that a 2-functor gives.
-/
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.Lemmas.FoamCategories.PresentedFunctor.IdempotentLift
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# 2-functors between idempotent completions

A 2-functor `Φ` extends to the idempotent completions: the 1-morphism `(f, e)` given by an
idempotent `e` on `f` goes to `(Φ f, Φ e)`. The extension is unique up to isomorphism on each
category of 1-morphisms, it is additive or linear if `Φ` is, and it commutes with shifts if `Φ`
does.

* `FurtherTheory.Foamation.completed`: the extension.
* `FurtherTheory.Foamation.completedIso`: its values.
* `FurtherTheory.Foamation.completedRestrictIso`, `FurtherTheory.Foamation.nonempty_iso_completed`:
  it extends `Φ` and is the only extension.
* `FurtherTheory.Foamation.completedShiftIso`: it commutes with shifts.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Bicategory Idempotents FoamCat
open LocalIdempotentCompletion (inclusion of)

noncomputable section

namespace FurtherTheory.Foamation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  (Φ : Pseudofunctor B C)

/-- The 2-functor between the idempotent completions that a 2-functor gives. -/
def completed : Pseudofunctor (LocalIdempotentCompletion B) (LocalIdempotentCompletion C) :=
  idempotentLift (Φ.comp (inclusion C))

variable {Φ} {a b : LocalIdempotentCompletion B}

/-- The image of an idempotent is an idempotent on the image. -/
def imageOfIdempotent (P : a ⟶ b) : IdempotentImage (Φ.comp (inclusion C)) P.p where
  obj := ((functorExtension₂ _ _).obj (Φ.mapFunctor a.as b.as)).obj P
  incl := ⟨Φ.map₂ P.p, by
    show Φ.map₂ P.p ≫ Φ.map₂ P.p ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Φ.map₂_comp, P.idem]⟩
  proj := ⟨Φ.map₂ P.p, by
    show 𝟙 _ ≫ Φ.map₂ P.p ≫ Φ.map₂ P.p = _
    rw [Category.id_comp, ← Φ.map₂_comp, P.idem]⟩
  incl_proj := Karoubi.Hom.ext (by
    show Φ.map₂ P.p ≫ Φ.map₂ P.p = Φ.map₂ P.p
    rw [← Φ.map₂_comp, P.idem])
  proj_incl := Karoubi.Hom.ext (by
    show Φ.map₂ P.p ≫ Φ.map₂ P.p = Φ.map₂ P.p
    rw [← Φ.map₂_comp, P.idem])

variable (Φ a b)

/-- The functor `(f, e) ↦ (Φ f, Φ e)`. -/
def imageFunctor : (a ⟶ b) ⥤ ((completed Φ).obj a ⟶ (completed Φ).obj b) :=
  (functorExtension₂ (a.as ⟶ b.as) (Φ.obj a.as ⟶ Φ.obj b.as)).obj (Φ.mapFunctor a.as b.as)

/-- The 2-functor between the idempotent completions takes `(f, e)` to `(Φ f, Φ e)`. -/
def completedIso : (completed Φ).mapFunctor a b ≅ imageFunctor Φ a b :=
  NatIso.ofComponents (fun P => idempotentLiftIso _ (imageOfIdempotent P)) fun {P Q} φ => by
    let U : IdempotentImage (Φ.comp (inclusion C)) P.p := IdempotentImage.ofKaroubi _ P
    let V : IdempotentImage (Φ.comp (inclusion C)) Q.p := IdempotentImage.ofKaroubi _ Q
    have h₁ : φ.f ≫ Q.p = φ.f := Karoubi.comp_p φ
    change U.mapHom V φ.f ≫ (V.iso (imageOfIdempotent Q)).hom =
      (U.iso (imageOfIdempotent P)).hom ≫ _
    clear_value U V
    simp only [IdempotentImage.mapHom, IdempotentImage.iso, Category.assoc,
      reassoc_of% V.proj_incl]
    refine (congrArg (U.incl ≫ ·) (Karoubi.Hom.ext ?_)).trans (Category.assoc _ _ _).symm
    show Φ.map₂ φ.f ≫ Φ.map₂ Q.p ≫ Φ.map₂ Q.p = Φ.map₂ P.p ≫ Φ.map₂ φ.f
    rw [← Φ.map₂_comp, Q.idem, ← Φ.map₂_comp, ← Φ.map₂_comp, h₁, Karoubi.p_comp φ]

variable {Φ a b}

/-- The 2-functor between the idempotent completions extends the given one. -/
def completedRestrictIso (a b : B) :
    (inclusion B).mapFunctor a b ⋙ (completed Φ).mapFunctor (of a) (of b) ≅
      Φ.mapFunctor a b ⋙ (inclusion C).mapFunctor (Φ.obj a) (Φ.obj b) :=
  Functor.isoWhiskerLeft _ (completedIso Φ (of a) (of b)) ≪≫
    (functorExtension₂CompWhiskeringLeftToKaroubiIso (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).app
      (Φ.mapFunctor a b)

/-- Up to isomorphism it is the only extension. -/
theorem nonempty_iso_completed {a b : B}
    (G : (of a ⟶ of b) ⥤ (of (Φ.obj a) ⟶ of (Φ.obj b)))
    (e : (inclusion B).mapFunctor a b ⋙ G ≅
      Φ.mapFunctor a b ⋙ (inclusion C).mapFunctor (Φ.obj a) (Φ.obj b)) :
    Nonempty (G ≅ (completed Φ).mapFunctor (of a) (of b)) :=
  ⟨(karoubiUniversal₁ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).inverse.preimageIso
    (e ≪≫ (completedRestrictIso a b).symm)⟩

section Linear

variable [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : C, Preadditive (a ⟶ b)]

/-- It is additive if the given 2-functor is. -/
theorem completed_additive (h : (Φ.mapFunctor a.as b.as).Additive) :
    ((completed Φ).mapFunctor a b).Additive := by
  have : (imageFunctor Φ a b).Additive := ⟨Karoubi.Hom.ext h.map_add⟩
  exact Functor.additive_of_iso (completedIso Φ a b).symm

/-- It is linear if the given 2-functor is. -/
theorem completed_linear (k : Type*) [Semiring k] [∀ a b : B, Linear k (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] (h : (Φ.mapFunctor a.as b.as).Linear k) :
    ((completed Φ).mapFunctor a b).Linear k := by
  have : (imageFunctor Φ a b).Linear k := ⟨fun _ _ => Karoubi.Hom.ext (h.map_smul _ _)⟩
  exact Functor.linear_of_iso k (completedIso Φ a b).symm

end Linear

section Shift

variable [∀ a b : B, HasShift (a ⟶ b) ℤ] [∀ a b : C, HasShift (a ⟶ b) ℤ]

/-- It commutes with the shifts if the given 2-functor does. -/
def completedShiftIso [(Φ.mapFunctor a.as b.as).CommShift ℤ] (t : ℤ) :
    LocalIdempotentCompletion.shiftFunctor a b t ⋙ (completed Φ).mapFunctor a b ≅
      (completed Φ).mapFunctor a b ⋙ LocalIdempotentCompletion.shiftFunctor _ _ t :=
  Functor.isoWhiskerLeft _ (completedIso Φ a b) ≪≫
    (functorExtension₂ (a.as ⟶ b.as) _).mapIso ((Φ.mapFunctor a.as b.as).commShiftIso t) ≪≫
      Functor.isoWhiskerRight (completedIso Φ a b).symm
        (LocalIdempotentCompletion.shiftFunctor ((completed Φ).obj a) ((completed Φ).obj b) t)

end Shift

end FurtherTheory.Foamation
