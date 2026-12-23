/-
Images of equal 1-morphisms, and signs of isomorphisms.
-/
import Canon.Bicategory.Preadditive
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Isomorphisms from the images of 1-morphisms

Let isomorphisms from the images of some 1-morphisms under a 2-functor be compatible with identities
and composition.  They stay so if the 1-morphisms are replaced by equal ones, and if the
isomorphisms get signs that are multiplicative.

* `FurtherTheory.mapEq_unit`, `FurtherTheory.mapEq_comp`, `FurtherTheory.mapEq_conj`: equal
  1-morphisms.
* `FurtherTheory.comp_mapId_hom`, `FurtherTheory.comp_mapComp_hom`: a strict 2-functor in front.
* `FurtherTheory.smul_iso_comp`, `FurtherTheory.smul_iso_conj`: signs.
-/

open CategoryTheory Bicategory

namespace FurtherTheory

section Equal

variable {B D : Type*} [Bicategory B] [Bicategory D] (Φ : Pseudofunctor B D)

/-- The images of equal 1-morphisms are isomorphic. -/
abbrev mapEq {a b : B} {f f' : a ⟶ b} (h : f = f') : Φ.map f ≅ Φ.map f' :=
  eqToIso (congrArg Φ.map h)

/-- Equal 1-morphisms in the compatibility with identities. -/
theorem mapEq_unit {a : B} {f f' e : a ⟶ a} (h : f = f') (h' : e = 𝟙 a) {φ : f ⟶ e}
    {φ' : f' ⟶ 𝟙 a} (hφ : φ ≫ eqToHom h' = eqToHom h ≫ φ') {Z : Φ.obj a ⟶ Φ.obj a}
    (L : Φ.map f' ≅ Z) :
    (mapEq Φ h ≪≫ L).inv ≫ Φ.map₂ φ ≫ Φ.map₂ (eqToHom h') ≫ (Φ.mapId a).hom =
      L.inv ≫ Φ.map₂ φ' ≫ (Φ.mapId a).hom := by
  subst h h'
  obtain rfl : φ = φ' := by simpa using hφ
  simp

/-- Equal 1-morphisms in the compatibility with composition. -/
theorem mapEq_comp {a b c : B} {f₁ f₁' : a ⟶ b} {f₂ f₂' : b ⟶ c} {f f' e : a ⟶ c} (h : f = f')
    (h₁ : f₁ = f₁') (h₂ : f₂ = f₂') (h' : e = f₁ ≫ f₂) {φ : f ⟶ e} {φ' : f' ⟶ f₁' ≫ f₂'}
    (hφ : φ ≫ eqToHom (h'.trans (congrArg₂ _ h₁ h₂)) = eqToHom h ≫ φ') {Z : Φ.obj a ⟶ Φ.obj c}
    {X : Φ.obj a ⟶ Φ.obj b} {Y : Φ.obj b ⟶ Φ.obj c} (L : Φ.map f' ≅ Z) (L₁ : Φ.map f₁' ≅ X)
    (L₂ : Φ.map f₂' ≅ Y) :
    (mapEq Φ h ≪≫ L).inv ≫ Φ.map₂ φ ≫ (Φ.map₂ (eqToHom h') ≫ (Φ.mapComp f₁ f₂).hom) ≫
        (mapEq Φ h₁ ≪≫ L₁).hom ▷ Φ.map f₂ ≫ X ◁ (mapEq Φ h₂ ≪≫ L₂).hom =
      L.inv ≫ Φ.map₂ φ' ≫ (Φ.mapComp f₁' f₂').hom ≫ L₁.hom ▷ Φ.map f₂' ≫ X ◁ L₂.hom := by
  subst h h₁ h₂ h'
  obtain rfl : φ = φ' := by simpa using hφ
  simp

/-- Equal 1-morphisms around a 2-morphism. -/
theorem mapEq_conj {a b : B} {f f' g g' : a ⟶ b} (hf : f = f') (hg : g = g') {φ : f ⟶ g}
    {φ' : f' ⟶ g'} (hφ : φ ≫ eqToHom hg = eqToHom hf ≫ φ') {Z Z' : Φ.obj a ⟶ Φ.obj b}
    (L : Φ.map f' ≅ Z) (L' : Φ.map g' ≅ Z') :
    (mapEq Φ hf ≪≫ L).inv ≫ Φ.map₂ φ ≫ (mapEq Φ hg ≪≫ L').hom = L.inv ≫ Φ.map₂ φ' ≫ L'.hom := by
  subst hf hg
  obtain rfl : φ = φ' := by simpa using hφ
  simp

end Equal

section Composite

variable {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D] (F : StrictPseudofunctor B C)
  (Φ : Pseudofunctor C D)

/-- Identities under a 2-functor after a strict one. -/
theorem comp_mapId_hom (a : B) : ((F.toPseudofunctor.comp Φ).mapId a).hom =
    Φ.map₂ (eqToHom (F.map_id a)) ≫ (Φ.mapId (F.obj a)).hom := by
  change Φ.map₂ (F.mapId a).hom ≫ _ = _
  rw [F.mapId_eq_eqToIso]
  rfl

/-- Composites under a 2-functor after a strict one. -/
theorem comp_mapComp_hom {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    ((F.toPseudofunctor.comp Φ).mapComp f g).hom =
      Φ.map₂ (eqToHom (F.map_comp f g)) ≫ (Φ.mapComp (F.map f) (F.map g)).hom := by
  change Φ.map₂ (F.mapComp f g).hom ≫ _ = _
  rw [F.mapComp_eq_eqToIso]
  rfl

end Composite

section Signs

variable {D : Type*} [Bicategory D] [∀ a b : D, Preadditive (a ⟶ b)]

/-- The sign `1` of an isomorphism. -/
theorem one_smul_iso {a b : D} {f g : a ⟶ b} (e : f ≅ g) : (1 : ℤˣ) • e = e :=
  Iso.ext (one_smul ..)

/-- Signs of isomorphisms around a 2-morphism. -/
theorem smul_iso_conj {a b : D} {f f' g g' : a ⟶ b} (s t : ℤˣ) (e : f ≅ f') (e' : g ≅ g')
    (φ : f ⟶ g) : (s • e).inv ≫ φ ≫ (t • e').hom = (s * t) • (e.inv ≫ φ ≫ e'.hom) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp

/-- Signs of isomorphisms in the compatibility with composition. -/
theorem smul_iso_comp [LocallyPreadditive D] {a b c : D} {f₁ g₁ : a ⟶ b} {f₂ g₂ : b ⟶ c}
    {f g : a ⟶ c} (s t : ℤˣ) (e₁ : f₁ ≅ g₁) (e₂ : f₂ ≅ g₂) (e : f ≅ g) {h : a ⟶ c} (φ : f ⟶ h)
    (ψ : h ⟶ f₁ ≫ f₂) :
    ((t * s) • e).inv ≫ φ ≫ ψ ≫ (s • e₁).hom ▷ f₂ ≫ g₁ ◁ (t • e₂).hom =
      e.inv ≫ φ ≫ ψ ≫ e₁.hom ▷ f₂ ≫ g₁ ◁ e₂.hom := by
  have h₁ : ∀ η : f₁ ⟶ g₁, (-η) ▷ f₂ = -η ▷ f₂ :=
    map_neg (AddMonoidHom.mk' (· ▷ f₂) fun η θ => LocallyPreadditive.add_whiskerRight η θ f₂)
  have h₂ : ∀ η : f₂ ⟶ g₂, g₁ ◁ (-η) = -g₁ ◁ η :=
    map_neg (AddMonoidHom.mk' (g₁ ◁ ·) fun η θ => LocallyPreadditive.whiskerLeft_add g₁ η θ)
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [h₁, h₂]

end Signs

end FurtherTheory
