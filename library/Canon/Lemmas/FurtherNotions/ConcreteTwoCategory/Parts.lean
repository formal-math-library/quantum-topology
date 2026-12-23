/-
Parts of a concrete 2-category with the same objects.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory

/-!
# Parts of a concrete 2-category

The invertible 2-morphisms of a concrete 2-category form a concrete 2-category with the same
objects and morphisms, and its faithful morphisms form one with the same objects. Both have strict
fibre products along isofibrations.

## Main definitions

* `FurtherNotions.invertiblePart K`: the invertible 2-morphisms of `K`.
* `FurtherNotions.faithfulPart K`: the faithful morphisms of `K`.
-/

universe u v

noncomputable section

open CategoryTheory FieldTheoryResults

namespace FurtherNotions

variable {A B C X : Type*} [Category A] [Category B] [Category C] [Category X] {F : A ⥤ B}
  {G : C ⥤ B}

/-- A natural transformation into a strict fibre product is invertible when both components are. -/
theorem isIso_of_isIso_components {J K : X ⥤ StrictPullback F G} {α : J ⟶ K}
    (h₁ : IsIso (Functor.whiskerRight α (StrictPullback.π₁ F G)))
    (h₂ : IsIso (Functor.whiskerRight α (StrictPullback.π₂ F G))) : IsIso α := by
  have (x : X) : IsIso (α.app x) :=
    (StrictPullback.isoMk ((asIso (Functor.whiskerRight α (StrictPullback.π₁ F G))).app x)
      ((asIso (Functor.whiskerRight α (StrictPullback.π₂ F G))).app x) (α.app x).w).isIso_hom
  exact NatIso.isIso_of_isIso_app α

/-- The invertible 2-morphisms of a concrete 2-category. -/
def invertiblePart (K : ConcreteTwoCategory.{u, v}) : ConcreteTwoCategory.{u, v} :=
  { K with
    IsTwoCell := fun a b α => K.IsTwoCell a b α ∧ IsIso α
    twoCell_id := fun a => ⟨K.twoCell_id a, inferInstance⟩
    twoCell_comp := fun ⟨h, _⟩ ⟨h', _⟩ => ⟨K.twoCell_comp h h', inferInstance⟩
    twoCell_inv := fun h => ⟨K.twoCell_inv h.1, inferInstance⟩
    twoCell_whiskerLeft := fun a _ _ _ _ _ ⟨h, _⟩ => ⟨K.twoCell_whiskerLeft a h, inferInstance⟩
    twoCell_whiskerRight := fun ⟨h, _⟩ _ c => ⟨K.twoCell_whiskerRight h c, inferInstance⟩
    twoCell_ext := fun h₁ h₂ => ⟨K.twoCell_ext h₁.1 h₂.1, isIso_of_isIso_components h₁.2 h₂.2⟩ }

/-- The first projection of a strict fibre product is faithful when the second functor is. -/
theorem faithful_fst (h : G.Faithful) : (StrictPullback.π₁ F G).Faithful where
  map_injective {x _ f g} e := StrictPullback.hom_ext e (G.map_injective
    ((cancel_epi (eqToHom x.eq)).1 (f.w.symm.trans ((congrArg (F.map · ≫ _) e).trans g.w))))

/-- The second projection is faithful when the first functor is. -/
theorem faithful_snd (h : F.Faithful) : (StrictPullback.π₂ F G).Faithful where
  map_injective {_ y f g} e := StrictPullback.hom_ext (F.map_injective
    ((cancel_mono (eqToHom y.eq)).1 (f.w.trans ((congrArg (_ ≫ G.map ·) e).trans g.w.symm)))) e

/-- Equal functors with structure are equal as faithful ones, and conversely. -/
theorem sigma_faithful_iff {P : (A ⥤ B) → Type*} {J J' : A ⥤ B} {a : {_a : P J // J.Faithful}}
    {a' : {_a : P J' // J'.Faithful}} :
    (⟨J, a⟩ : Σ J, {_a : P J // J.Faithful}) = ⟨J', a'⟩ ↔ (⟨J, a.1⟩ : Σ J, P J) = ⟨J', a'.1⟩ := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨a', ha'⟩ := a'
  constructor <;> intro h <;> cases h <;> rfl

/-- The faithful morphisms of a concrete 2-category. -/
def faithfulPart (K : ConcreteTwoCategory.{u, v}) : ConcreteTwoCategory.{u, v} where
  Str := K.Str
  MapStr S T F := {_a : K.MapStr S T F // F.Faithful}
  IsTwoCell a b α := K.IsTwoCell a.1 b.1 α
  idStr S := ⟨K.idStr S, inferInstance⟩
  compStr a b := ⟨K.compStr a.1 b.1, haveI := a.2; haveI := b.2; inferInstance⟩
  id_compStr a := Subtype.ext (K.id_compStr a.1)
  compStr_id a := Subtype.ext (K.compStr_id a.1)
  compStr_assoc a b c := Subtype.ext (K.compStr_assoc a.1 b.1 c.1)
  twoCell_id a := K.twoCell_id a.1
  twoCell_comp := K.twoCell_comp
  twoCell_inv := K.twoCell_inv
  twoCell_whiskerLeft a := K.twoCell_whiskerLeft a.1
  twoCell_whiskerRight h _ c := K.twoCell_whiskerRight h c.1
  pullbackStr a b := K.pullbackStr a.1 b.1
  fstStr a b := ⟨K.fstStr a.1 b.1, faithful_fst b.2⟩
  sndStr a b := ⟨K.sndStr a.1 b.1, faithful_snd a.2⟩
  square a b := sigma_faithful_iff.2 (K.square a.1 b.1)
  liftStr l m h := ⟨K.liftStr l.1 m.1 (sigma_faithful_iff.1 h), haveI := l.2
    { map_injective := fun e => Functor.map_injective _ (congrArg StrictPullback.Hom.fst e) }⟩
  liftStr_fst l m h := Subtype.ext (K.liftStr_fst l.1 m.1 (sigma_faithful_iff.1 h))
  liftStr_snd l m h := Subtype.ext (K.liftStr_snd l.1 m.1 (sigma_faithful_iff.1 h))
  mapStr_ext h₁ h₂ := Subtype.ext
    (K.mapStr_ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
  twoCell_ext := K.twoCell_ext

end FurtherNotions
