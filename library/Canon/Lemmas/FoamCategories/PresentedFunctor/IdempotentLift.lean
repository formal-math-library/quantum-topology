/-
Extending pseudofunctors to idempotent completions.
-/
import Canon.CategoryTheory.Bicategory.LocalIdempotentCompletion
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Pseudofunctors on the idempotent completion

A pseudofunctor into a bicategory whose categories of 1-morphisms are idempotent complete extends
to the idempotent completion of its source: a 1-morphism with an idempotent goes to the image of
the image of the idempotent, and a 2-morphism to its image, cut down to these.

* `FoamCat.IdempotentImage`: an image of the image of an idempotent.
* `FoamCat.imageLift`: the extension by given images.
* `FoamCat.idempotentLift`: the extension by chosen images.
* `FoamCat.idempotentLiftIso`: its value on a 1-morphism is any image of the idempotent.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

open CategoryTheory Bicategory Idempotents

namespace FoamCat

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : Pseudofunctor B D) {a b c d : B}

/-- A pseudofunctor takes a horizontal composite to the conjugate of the horizontal composite. -/
theorem map₂_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    F.map₂ (hcomp₂ η θ) =
      (F.mapComp f g).hom ≫ hcomp₂ (F.map₂ η) (F.map₂ θ) ≫ (F.mapComp f' g').inv := by
  simp [hcomp₂]

/-- A retract of the image of a 1-morphism that splits the image of an idempotent on it. -/
structure IdempotentImage {f : a ⟶ b} (p : f ⟶ f) where
  /-- The retract. -/
  obj : F.obj a ⟶ F.obj b
  /-- The inclusion. -/
  incl : obj ⟶ F.map f
  /-- The projection. -/
  proj : F.map f ⟶ obj
  /-- The projection is a left inverse of the inclusion. -/
  incl_proj : incl ≫ proj = 𝟙 obj
  /-- The projection followed by the inclusion is the image of the idempotent. -/
  proj_incl : proj ≫ incl = F.map₂ p

namespace IdempotentImage

attribute [reassoc (attr := simp)] incl_proj

variable {F} {f : a ⟶ b} {p : f ⟶ f} {g : a ⟶ b} {q : g ⟶ g} {h : a ⟶ b} {r : h ⟶ h}
  (S : IdempotentImage F p) (T : IdempotentImage F q) (U : IdempotentImage F r)

/-- The image of the idempotent fixes the inclusion. -/
@[reassoc (attr := simp)]
theorem incl_map₂ : S.incl ≫ F.map₂ p = S.incl := by
  rw [← S.proj_incl, S.incl_proj_assoc]

/-- The image of the idempotent fixes the projection. -/
@[reassoc (attr := simp)]
theorem map₂_proj : F.map₂ p ≫ S.proj = S.proj := by
  rw [← S.proj_incl, Category.assoc, S.incl_proj, Category.comp_id]

/-- Two images of the same idempotent are isomorphic. -/
def iso (S' : IdempotentImage F p) : S.obj ≅ S'.obj where
  hom := S.incl ≫ S'.proj
  inv := S'.incl ≫ S.proj
  hom_inv_id := by rw [Category.assoc, reassoc_of% S'.proj_incl, S.map₂_proj, S.incl_proj]
  inv_hom_id := by rw [Category.assoc, reassoc_of% S.proj_incl, S'.map₂_proj, S'.incl_proj]

/-- The image of a 2-morphism between images of idempotents. -/
def mapHom (φ : f ⟶ g) : S.obj ⟶ T.obj := S.incl ≫ F.map₂ φ ≫ T.proj

/-- The idempotent goes to the identity of its image. -/
theorem mapHom_self : S.mapHom S p = 𝟙 _ := by simp [mapHom]

/-- Images of composites compose. -/
theorem mapHom_comp (φ : f ⟶ g) (ψ : g ⟶ h) (hψ : q ≫ ψ = ψ) :
    S.mapHom U (φ ≫ ψ) = S.mapHom T φ ≫ T.mapHom U ψ := by
  simp only [mapHom, Category.assoc, reassoc_of% T.proj_incl]
  rw [← F.map₂_comp_assoc, ← F.map₂_comp_assoc, Category.assoc φ q ψ, hψ]

/-- An image of the identity of an identity is an identity. -/
def unitIso (E : IdempotentImage F (𝟙 (𝟙 a))) : E.obj ≅ 𝟙 (F.obj a) where
  hom := E.incl ≫ (F.mapId a).hom
  inv := (F.mapId a).inv ≫ E.proj
  hom_inv_id := by simp
  inv_hom_id := by simp [reassoc_of% E.proj_incl]

end IdempotentImage

section Comp

variable {F} {f : a ⟶ b} {p : f ⟶ f} {g : b ⟶ c} {q : g ⟶ g} {f' : a ⟶ b} {p' : f' ⟶ f'}
  {g' : b ⟶ c} {q' : g' ⟶ g'} (S : IdempotentImage F p) (T : IdempotentImage F q)
  (S' : IdempotentImage F p') (T' : IdempotentImage F q')
  (U : IdempotentImage F (hcomp₂ p q))

namespace IdempotentImage

/-- An image of a horizontal composite of idempotents is the composite of the images. -/
def compIso : U.obj ≅ S.obj ≫ T.obj where
  hom := U.incl ≫ (F.mapComp f g).hom ≫ hcomp₂ S.proj T.proj
  inv := hcomp₂ S.incl T.incl ≫ (F.mapComp f g).inv ≫ U.proj
  hom_inv_id := by
    simp only [Category.assoc, hcomp₂_comp_hcomp₂_assoc, proj_incl]
    rw [← reassoc_of% (map₂_hcomp₂ F p q), U.map₂_proj, U.incl_proj]
  inv_hom_id := by
    simp only [Category.assoc, reassoc_of% U.proj_incl, map₂_hcomp₂, Iso.inv_hom_id_assoc,
      hcomp₂_comp_hcomp₂, map₂_proj, incl_proj, hcomp₂_id]

/-- Whiskering on the left commutes with taking images. -/
theorem mapHom_whiskerLeft (U' : IdempotentImage F (hcomp₂ p q')) (φ : g ⟶ g')
    (hφ : q ≫ φ ≫ q' = φ) :
    U.mapHom U' (hcomp₂ p φ) =
      (compIso S T U).hom ≫ S.obj ◁ T.mapHom T' φ ≫ (compIso S T' U').inv := by
  have hw : S.obj ◁ T.mapHom T' φ = hcomp₂ (𝟙 S.obj) (T.mapHom T' φ) := by simp [hcomp₂]
  rw [hw]
  simp only [mapHom, compIso, map₂_hcomp₂, Category.assoc, hcomp₂_comp_hcomp₂_assoc,
    Category.id_comp, proj_incl, reassoc_of% T.proj_incl, ← F.map₂_comp, hφ]

/-- Whiskering on the right commutes with taking images. -/
theorem mapHom_whiskerRight (U' : IdempotentImage F (hcomp₂ p' q)) (φ : f ⟶ f')
    (hφ : p ≫ φ ≫ p' = φ) :
    U.mapHom U' (hcomp₂ φ q) =
      (compIso S T U).hom ≫ S.mapHom S' φ ▷ T.obj ≫ (compIso S' T U').inv := by
  have hw : S.mapHom S' φ ▷ T.obj = hcomp₂ (S.mapHom S' φ) (𝟙 T.obj) := by simp [hcomp₂]
  rw [hw]
  simp only [mapHom, compIso, map₂_hcomp₂, Category.assoc, hcomp₂_comp_hcomp₂_assoc,
    Category.id_comp, proj_incl, reassoc_of% S.proj_incl, ← F.map₂_comp, hφ]

/-- The images are compatible with the associators. -/
theorem mapHom_associator {k : c ⟶ d} {r : k ⟶ k} (R : IdempotentImage F r)
    (V : IdempotentImage F (hcomp₂ q r))
    (W : IdempotentImage F (hcomp₂ (hcomp₂ p q) r))
    (W' : IdempotentImage F (hcomp₂ p (hcomp₂ q r))) :
    W.mapHom W' (hcomp₂ (hcomp₂ p q) r ≫ (α_ f g k).hom) =
      (compIso U R W).hom ≫ (compIso S T U).hom ▷ R.obj ≫ (α_ S.obj T.obj R.obj).hom ≫
        S.obj ◁ (compIso T R V).inv ≫ (compIso S V W').inv := by
  have h₁ : hcomp₂ U.proj R.proj ≫ (compIso S T U).hom ▷ R.obj =
      (F.mapComp f g).hom ▷ F.map k ≫ hcomp₂ (hcomp₂ S.proj T.proj) R.proj := by
    have hw : (compIso S T U).hom ▷ R.obj = hcomp₂ (compIso S T U).hom (𝟙 R.obj) := by
      simp [hcomp₂]
    rw [hw, hcomp₂_comp_hcomp₂, Category.comp_id]
    have e : U.proj ≫ (compIso S T U).hom = (F.mapComp f g).hom ≫ hcomp₂ S.proj T.proj := by
      simp only [compIso, reassoc_of% U.proj_incl, map₂_hcomp₂, Category.assoc,
        Iso.inv_hom_id_assoc, hcomp₂_comp_hcomp₂, map₂_proj]
    rw [e]
    simp only [hcomp₂, comp_whiskerRight, Category.assoc]
  have h₂ : hcomp₂ S.proj (hcomp₂ T.proj R.proj) ≫ S.obj ◁ (compIso T R V).inv ≫
      hcomp₂ S.incl V.incl =
        hcomp₂ (F.map₂ p) (hcomp₂ (F.map₂ q) (F.map₂ r)) ≫ F.map f ◁ (F.mapComp g k).inv := by
    have hw : S.obj ◁ (compIso T R V).inv = hcomp₂ (𝟙 S.obj) (compIso T R V).inv := by
      simp [hcomp₂]
    rw [hw, hcomp₂_comp_hcomp₂, hcomp₂_comp_hcomp₂, Category.id_comp, ← hcomp₂_comp_right]
    simp only [compIso, Category.assoc, hcomp₂_comp_hcomp₂_assoc, proj_incl, V.proj_incl,
      map₂_hcomp₂, Iso.inv_hom_id_assoc, incl_map₂]
  have h₃ : F.map f ◁ (F.mapComp g k).inv ≫
      hcomp₂ (F.map₂ p) (F.map₂ (hcomp₂ q r)) =
        hcomp₂ (F.map₂ p) (hcomp₂ (F.map₂ q) (F.map₂ r)) ≫ F.map f ◁ (F.mapComp g k).inv := by
    have hw : F.map f ◁ (F.mapComp g k).inv = hcomp₂ (𝟙 _) (F.mapComp g k).inv := by
      simp [hcomp₂]
    rw [← hcomp₂_comp_right, hw, hcomp₂_comp_hcomp₂, Category.id_comp, map₂_hcomp₂,
      Iso.inv_hom_id_assoc]
  have h₄ : hcomp₂ (hcomp₂ p q) r ≫ (α_ f g k).hom =
      (α_ f g k).hom ≫ hcomp₂ p (hcomp₂ q r) := (associator_hom_hcomp₂ p q r).symm
  calc
    _ = W.incl ≫ F.map₂ (α_ f g k).hom ≫ F.map₂ (hcomp₂ p (hcomp₂ q r)) ≫ W'.proj := by
      rw [mapHom, h₄, F.map₂_comp_assoc]
    _ = W.incl ≫ (F.mapComp (f ≫ g) k).hom ≫ (F.mapComp f g).hom ▷ F.map k ≫
        (α_ _ _ _).hom ≫ hcomp₂ (F.map₂ p) (hcomp₂ (F.map₂ q) (F.map₂ r)) ≫
          F.map f ◁ (F.mapComp g k).inv ≫ (F.mapComp f (g ≫ k)).inv ≫ W'.proj := by
      rw [F.map₂_associator, map₂_hcomp₂ F p (hcomp₂ q r)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h₃]
    _ = _ := by
      rw [← reassoc_of% h₂, associator_hom_hcomp₂_assoc, ← reassoc_of% h₁]
      simp only [compIso, Category.assoc]

/-- The images are compatible with the left unitors. -/
theorem mapHom_leftUnitor {k : a ⟶ b} {r : k ⟶ k} (R : IdempotentImage F r)
    (E : IdempotentImage F (𝟙 (𝟙 a)))
    (W : IdempotentImage F (hcomp₂ (𝟙 (𝟙 a)) r)) :
    W.mapHom R ((λ_ k).hom ≫ r) =
      (compIso E R W).hom ≫ E.unitIso.hom ▷ R.obj ≫ (λ_ R.obj).hom := by
  have h : hcomp₂ E.proj R.proj ≫ E.unitIso.hom ▷ R.obj ≫ (λ_ R.obj).hom =
      (F.mapId a).hom ▷ F.map k ≫ (λ_ (F.map k)).hom ≫ R.proj := by
    simp only [hcomp₂, unitIso, Category.assoc, whisker_exchange_assoc, id_whiskerLeft,
      Iso.inv_hom_id, Category.comp_id, ← comp_whiskerRight_assoc, reassoc_of% E.proj_incl]
    simp
  simp only [mapHom, compIso, Category.assoc, h]
  rw [F.map₂_comp_assoc, R.map₂_proj, F.map₂_left_unitor]
  simp

/-- The images are compatible with the right unitors. -/
theorem mapHom_rightUnitor {k : a ⟶ b} {r : k ⟶ k} (R : IdempotentImage F r)
    (E : IdempotentImage F (𝟙 (𝟙 b)))
    (W : IdempotentImage F (hcomp₂ r (𝟙 (𝟙 b)))) :
    W.mapHom R ((ρ_ k).hom ≫ r) =
      (compIso R E W).hom ≫ R.obj ◁ E.unitIso.hom ≫ (ρ_ R.obj).hom := by
  have h : hcomp₂ R.proj E.proj ≫ R.obj ◁ E.unitIso.hom ≫ (ρ_ R.obj).hom =
      F.map k ◁ (F.mapId b).hom ≫ (ρ_ (F.map k)).hom ≫ R.proj := by
    simp only [hcomp₂, unitIso, Category.assoc, ← whiskerLeft_comp_assoc,
      reassoc_of% E.proj_incl]
    simp [← whisker_exchange_assoc]
  simp only [mapHom, compIso, Category.assoc, h]
  rw [F.map₂_comp_assoc, R.map₂_proj, F.map₂_right_unitor]
  simp

end IdempotentImage

end Comp

open IdempotentImage in
/-- The extension of a pseudofunctor to the idempotent completion by given images of the
idempotents. -/
def imageLift
    (S : ∀ {a b : LocalIdempotentCompletion B} (P : a ⟶ b), IdempotentImage F P.p) :
    Pseudofunctor (LocalIdempotentCompletion B) D where
  obj a := F.obj a.as
  map P := (S P).obj
  map₂ {_ _ P Q} φ := (S P).mapHom (S Q) φ.f
  map₂_id P := (S P).mapHom_self
  map₂_comp {_ _ P Q R} φ ψ := (S P).mapHom_comp (S Q) (S R) φ.f ψ.f (Karoubi.p_comp ψ)
  mapId a := (S (𝟙 a)).unitIso
  mapComp P Q := compIso (S P) (S Q) (S (P ≫ Q))
  map₂_whisker_left {_ _ _} P {Q R} φ :=
    mapHom_whiskerLeft (S P) (S Q) (S R) (S (P ≫ Q)) (S (P ≫ R)) φ.f φ.comm
  map₂_whisker_right {_ _ _ P Q} φ R :=
    mapHom_whiskerRight (S P) (S R) (S Q) (S (P ≫ R)) (S (Q ≫ R)) φ.f φ.comm
  map₂_associator P Q R :=
    mapHom_associator (S P) (S Q) (S (P ≫ Q)) (S R) (S (Q ≫ R)) (S ((P ≫ Q) ≫ R)) (S (P ≫ Q ≫ R))
  map₂_left_unitor P := mapHom_leftUnitor (S P) (S (𝟙 _)) (S (𝟙 _ ≫ P))
  map₂_right_unitor P := mapHom_rightUnitor (S P) (S (𝟙 _)) (S (P ≫ 𝟙 _))

/-- The extension is additive on 2-morphisms if the pseudofunctor is. -/
theorem imageLift_map₂_add [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : D, Preadditive (a ⟶ b)]
    (hF : ∀ {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g), F.map₂ (η + θ) = F.map₂ η + F.map₂ θ)
    (S : ∀ {a b : LocalIdempotentCompletion B} (P : a ⟶ b), IdempotentImage F P.p)
    {a b : LocalIdempotentCompletion B} {P Q : a ⟶ b} (φ ψ φψ : P ⟶ Q)
    (h : φψ.f = φ.f + ψ.f) :
    (imageLift F S).map₂ φψ = (imageLift F S).map₂ φ + (imageLift F S).map₂ ψ := by
  change (S P).mapHom _ φψ.f = (S P).mapHom _ φ.f + (S P).mapHom _ ψ.f
  simp [IdempotentImage.mapHom, h, hF]
  rfl

variable [∀ a b : D, IsIdempotentComplete (a ⟶ b)]

/-- A chosen image of an idempotent. -/
def IdempotentImage.choice {f : a ⟶ b} (p : f ⟶ f) (hp : p ≫ p = p) : IdempotentImage F p :=
  have h := IsIdempotentComplete.idempotents_split (F.map f) (F.map₂ p)
    ((F.map₂_comp _ _).symm.trans (congrArg F.map₂ hp))
  { obj := h.choose
    incl := h.choose_spec.choose
    proj := h.choose_spec.choose_spec.choose
    incl_proj := h.choose_spec.choose_spec.choose_spec.1
    proj_incl := h.choose_spec.choose_spec.choose_spec.2 }

/-- The chosen image of a 1-morphism of the idempotent completion. -/
abbrev IdempotentImage.ofKaroubi {a b : LocalIdempotentCompletion B} (P : a ⟶ b) :
    IdempotentImage F P.p :=
  IdempotentImage.choice F P.p P.idem

/-- The extension to the idempotent completion of a pseudofunctor into a bicategory with
idempotent complete categories of 1-morphisms. -/
def idempotentLift : Pseudofunctor (LocalIdempotentCompletion B) D :=
  imageLift F (IdempotentImage.ofKaroubi F)

/-- The extension takes a 1-morphism to any image of its idempotent. -/
def idempotentLiftIso {a b : LocalIdempotentCompletion B} {P : a ⟶ b}
    (S : IdempotentImage F P.p) : (idempotentLift F).map P ≅ S.obj :=
  (IdempotentImage.ofKaroubi F P).iso S

end FoamCat
