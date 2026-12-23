import Canon.Lemmas.HigherCat.DiscreteNerveComplete

/-!
# The walking retract

The category with two objects `big` and `small`, a projection `big ⟶ small` and an inclusion
`small ⟶ big` whose composite on `small` is the identity. Its only endomorphism of `big` besides
the identity is the idempotent `e`, and its only isomorphisms are identities, so its nerve with
discrete levels is a complete Segal space.

## Main definitions

* `HigherFusion.WalkingRetract`: the walking retract.
* `HigherFusion.WalkingRetract.desc`: the functor given by a retract in a category.
* `HigherFusion.WalkingRetract.IsEndOnly`: the objects of the full subcategory on `big`.
-/

universe v u

open CategoryTheory HigherCat

namespace HigherFusion

/-- The objects of the walking retract. -/
inductive WalkingRetract : Type u
  | big
  | small
  deriving DecidableEq

namespace WalkingRetract

/-- The morphisms of the walking retract. -/
inductive Hom : WalkingRetract.{u} → WalkingRetract.{u} → Type u
  | idBig : Hom .big .big
  | e : Hom .big .big
  | f : Hom .big .small
  | g : Hom .small .big
  | idSmall : Hom .small .small
  deriving DecidableEq

/-- Composition in the walking retract. -/
def Hom.comp : {a b c : WalkingRetract.{u}} → Hom a b → Hom b c → Hom a c
  | _, _, _, .idBig, h => h
  | _, _, _, .e, .idBig => .e
  | _, _, _, .e, .e => .e
  | _, _, _, .e, .f => .f
  | _, _, _, .f, .g => .e
  | _, _, _, .f, .idSmall => .f
  | _, _, _, .g, .idBig => .g
  | _, _, _, .g, .e => .g
  | _, _, _, .g, .f => .idSmall
  | _, _, _, .idSmall, h => h

/-- The identities of the walking retract. -/
def Hom.id : (a : WalkingRetract.{u}) → Hom a a
  | .big => .idBig
  | .small => .idSmall

instance : SmallCategory WalkingRetract.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp {a b} h := by cases h <;> rfl
  comp_id {a b} h := by cases h <;> rfl
  assoc {a b c d} h h' h'' := by cases h <;> cases h' <;> cases h'' <;> rfl

/-- The idempotent of the walking retract. -/
abbrev idem : (big : WalkingRetract.{u}) ⟶ big := Hom.e

/-- The projection of the walking retract. -/
abbrev proj : (big : WalkingRetract.{u}) ⟶ small := Hom.f

/-- The inclusion of the walking retract. -/
abbrev incl : (small : WalkingRetract.{u}) ⟶ big := Hom.g

/-- The inclusion followed by the projection is the identity. -/
theorem incl_proj : incl.{u} ≫ proj = 𝟙 small := rfl

/-- The projection followed by the inclusion is the idempotent. -/
theorem proj_incl : proj.{u} ≫ incl = idem := rfl

/-- The idempotent is not the identity. -/
theorem idem_ne_id : idem.{u} ≠ 𝟙 big := fun h => nomatch (h : Hom.e.{u} = Hom.idBig)

/-- Every isomorphism of the walking retract is an identity. -/
theorem eq_eqToHom_of_isIso {a b : WalkingRetract.{u}} (h : a ⟶ b) [IsIso h] :
    ∃ hab : a = b, h = eqToHom hab := by
  have h₁ := IsIso.hom_inv_id h
  have h₂ := IsIso.inv_hom_id h
  revert h₁ h₂
  generalize inv h = k
  intro h₁ h₂
  cases h <;> cases k <;> first
    | exact ⟨rfl, rfl⟩
    | exact ⟨rfl, rfl⟩
    | (simp only [CategoryStruct.comp, CategoryStruct.id, Hom.comp, Hom.id, reduceCtorEq] at h₁ h₂)

/-- The nerve of the walking retract with discrete levels is a complete Segal space. -/
theorem isCompleteNFoldSegal_nerve :
    IsCompleteNFoldSegal (discreteSpace.obj (nerve WalkingRetract.{u})) :=
  (discreteSpace.isCompleteNFoldSegal_nerve_iff _).2 fun _ _ h _ => eq_eqToHom_of_isIso h

variable {C : Type u} [Category.{v} C] {X Y : C}

/-- The functor from the walking retract given by a retract `Y` of `X`. -/
def desc (p : X ⟶ Y) (i : Y ⟶ X) (w : i ≫ p = 𝟙 Y) : WalkingRetract.{u} ⥤ C where
  obj a := match a with
    | .big => X
    | .small => Y
  map {a b} h := match a, b, h with
    | _, _, .idBig => 𝟙 X
    | _, _, .e => p ≫ i
    | _, _, .f => p
    | _, _, .g => i
    | _, _, .idSmall => 𝟙 Y
  map_id a := by cases a <;> rfl
  map_comp {a b c} h h' := by
    change Hom a b at h
    cases h <;> cases h' <;> simp [CategoryStruct.comp, Hom.comp] <;>
      first
        | exact w.symm
        | simp [reassoc_of% w, w]

/-- The full subcategory of the walking retract on `big`. -/
abbrev IsEndOnly : ObjectProperty WalkingRetract.{u} := fun a => a = .big

/-- The value of a morphism at an idempotent `e`: `e` at the idempotent of the walking retract,
the identity elsewhere. -/
def idemValue (e : X ⟶ X) : {a b : WalkingRetract.{u}} → Hom a b → (X ⟶ X)
  | _, _, .e => e
  | _, _, _ => 𝟙 X

/-- The functor on the endomorphisms of `big` given by an idempotent. -/
def descIdem (e : X ⟶ X) (w : e ≫ e = e) : IsEndOnly.{u}.FullSubcategory ⥤ C where
  obj _ := X
  map h := idemValue e h.hom
  map_id a := by
    obtain ⟨a, rfl⟩ := a
    rfl
  map_comp {a b c} h h' := by
    obtain ⟨a, rfl⟩ := a
    obtain ⟨b, rfl⟩ := b
    obtain ⟨c, rfl⟩ := c
    change idemValue e (Hom.comp h.hom h'.hom) = idemValue e h.hom ≫ idemValue e h'.hom
    obtain ⟨h⟩ := h
    obtain ⟨h'⟩ := h'
    change Hom _ _ at h h'
    cases h <;> cases h' <;> simp [Hom.comp, idemValue, w]

end WalkingRetract

end HigherFusion
