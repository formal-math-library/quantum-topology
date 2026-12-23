/-
Relations between the cells of two bicategories that respect all operations.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# Relations between the cells of two bicategories

A relation between the cells of two bicategories `C` and `D` which respects identities,
composition, whiskering and the coherence isomorphisms relates every composite of 2-cells of `C`
to the composite of the same shape of related 2-cells of `D`.  If it is one-to-one on 2-cells, then
an equation between composites holds in `C` if and only if it holds in `D`.

The example to have in mind is a full sub-bicategory of `D` whose cells are stored in another way:
a cell of `C` is related to the same cell seen in `D`.

## Main definitions

* `FurtherTheorems.CellRelation C D`: such a relation.
* `FurtherTheorems.CellRelation.Obj`, `Hom`, `Cell`, `Iso`: the classes of related objects, 1-cells,
  2-cells and invertible 2-cells.  That two composites of the same shape are related is found by
  instance search.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

namespace FurtherTheorems

/-- A relation between the cells of two bicategories which respects identities, composition,
whiskering and the coherence isomorphisms, and is one-to-one on 2-cells. -/
structure CellRelation (C : Type u) [Bicategory.{w, v} C] (D : Type u') [Bicategory.{w', v'} D]
    where
  /-- The relation on objects. -/
  obj : C → D → Prop
  /-- The relation on 1-cells. -/
  hom {a b : C} {a' b' : D} : (a ⟶ b) → (a' ⟶ b') → Prop
  /-- The relation on 2-cells. -/
  cell {a b : C} {f g : a ⟶ b} {a' b' : D} {f' g' : a' ⟶ b'} : (f ⟶ g) → (f' ⟶ g') → Prop
  id₁ {a : C} {a' : D} (ha : obj a a') : hom (𝟙 a) (𝟙 a')
  comp₁ {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {a' b' c' : D} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : hom f f') (hg : hom g g') : hom (f ≫ g) (f' ≫ g')
  id₂ {a b : C} {f : a ⟶ b} {a' b' : D} {f' : a' ⟶ b'} (hf : hom f f') : cell (𝟙 f) (𝟙 f')
  comp₂ {a b : C} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} {a' b' : D} {f' g' h' : a' ⟶ b'}
    {η' : f' ⟶ g'} {θ' : g' ⟶ h'} (hη : cell η η') (hθ : cell θ θ') : cell (η ≫ θ) (η' ≫ θ')
  whiskerLeft {a b c : C} {f : a ⟶ b} {g h : b ⟶ c} {η : g ⟶ h} {a' b' c' : D} {f' : a' ⟶ b'}
    {g' h' : b' ⟶ c'} {η' : g' ⟶ h'} (hf : hom f f') (hη : cell η η') : cell (f ◁ η) (f' ◁ η')
  whiskerRight {a b c : C} {f g : a ⟶ b} {η : f ⟶ g} {h : b ⟶ c} {a' b' c' : D} {f' g' : a' ⟶ b'}
    {η' : f' ⟶ g'} {h' : b' ⟶ c'} (hη : cell η η') (hh : hom h h') : cell (η ▷ h) (η' ▷ h')
  associator_hom {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {a' b' c' d' : D}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d'} (hf : hom f f') (hg : hom g g') (hh : hom h h') :
    cell (α_ f g h).hom (α_ f' g' h').hom
  associator_inv {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {a' b' c' d' : D}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d'} (hf : hom f f') (hg : hom g g') (hh : hom h h') :
    cell (α_ f g h).inv (α_ f' g' h').inv
  leftUnitor_hom {a b : C} {f : a ⟶ b} {a' b' : D} {f' : a' ⟶ b'} (hf : hom f f') :
    cell (λ_ f).hom (λ_ f').hom
  leftUnitor_inv {a b : C} {f : a ⟶ b} {a' b' : D} {f' : a' ⟶ b'} (hf : hom f f') :
    cell (λ_ f).inv (λ_ f').inv
  rightUnitor_hom {a b : C} {f : a ⟶ b} {a' b' : D} {f' : a' ⟶ b'} (hf : hom f f') :
    cell (ρ_ f).hom (ρ_ f').hom
  rightUnitor_inv {a b : C} {f : a ⟶ b} {a' b' : D} {f' : a' ⟶ b'} (hf : hom f f') :
    cell (ρ_ f).inv (ρ_ f').inv
  /-- The relation is one-to-one on 2-cells. -/
  eq_iff {a b : C} {f g : a ⟶ b} {η θ : f ⟶ g} {a' b' : D} {f' g' : a' ⟶ b'} {η' θ' : f' ⟶ g'}
    (hη : cell η η') (hθ : cell θ θ') : η = θ ↔ η' = θ'

namespace CellRelation

variable {C : Type u} [Bicategory.{w, v} C] {D : Type u'} [Bicategory.{w', v'} D]

/-- The relation read in the other direction. -/
def symm (R : CellRelation C D) : CellRelation D C where
  obj a' a := R.obj a a'
  hom f' f := R.hom f f'
  cell η' η := R.cell η η'
  id₁ := R.id₁
  comp₁ := R.comp₁
  id₂ := R.id₂
  comp₂ := R.comp₂
  whiskerLeft := R.whiskerLeft
  whiskerRight := R.whiskerRight
  associator_hom := R.associator_hom
  associator_inv := R.associator_inv
  leftUnitor_hom := R.leftUnitor_hom
  leftUnitor_inv := R.leftUnitor_inv
  rightUnitor_hom := R.rightUnitor_hom
  rightUnitor_inv := R.rightUnitor_inv
  eq_iff hη hθ := (R.eq_iff hη hθ).symm

variable (R : CellRelation C D)

/-- The objects `a` and `a'` are related. -/
class Obj (a : C) (a' : D) : Prop where
  out : R.obj a a'

/-- The 1-cells `f` and `f'` are related. -/
class Hom {a b : C} (f : a ⟶ b) {a' b' : D} (f' : a' ⟶ b') : Prop where
  out : R.hom f f'

/-- The 2-cells `η` and `η'` are related. -/
class Cell {a b : C} {f g : a ⟶ b} (η : f ⟶ g) {a' b' : D} {f' g' : a' ⟶ b'} (η' : f' ⟶ g') :
    Prop where
  out : R.cell η η'

/-- The invertible 2-cells `e` and `e'` are related, and so are their inverses. -/
class Iso {a b : C} {f g : a ⟶ b} (e : f ≅ g) {a' b' : D} {f' g' : a' ⟶ b'} (e' : f' ≅ g') :
    Prop where
  hom : R.cell e.hom e'.hom
  inv : R.cell e.inv e'.inv

/-- The coherence isomorphisms `i` and `i'`, inserted between two 2-cells, are related. -/
class Coh {a b : C} {f g : a ⟶ b} (i : BicategoricalCoherence f g) {a' b' : D} {f' g' : a' ⟶ b'}
    (i' : BicategoricalCoherence f' g') : Prop where
  out : R.Iso i.iso i'.iso

/-- An equation between 2-cells of `C` holds if and only if the one between related 2-cells of `D`
does. -/
theorem eq_iff_eq {a b : C} {f g : a ⟶ b} {η θ : f ⟶ g} {a' b' : D} {f' g' : a' ⟶ b'}
    {η' θ' : f' ⟶ g'} [hη : R.Cell η η'] [hθ : R.Cell θ θ'] : η = θ ↔ η' = θ' :=
  R.eq_iff hη.out hθ.out

variable {a b c d : C} {a' b' c' d' : D}

section Symm

variable {R} {f g : a ⟶ b} {f' g' : a' ⟶ b'}

instance [h : R.Obj a a'] : R.symm.Obj a' a :=
  ⟨h.out⟩

instance [h : R.Hom f f'] : R.symm.Hom f' f :=
  ⟨h.out⟩

instance {η : f ⟶ g} {η' : f' ⟶ g'} [h : R.Cell η η'] : R.symm.Cell η' η :=
  ⟨h.out⟩

instance {e : f ≅ g} {e' : f' ≅ g'} [h : R.Iso e e'] : R.symm.Iso e' e :=
  ⟨h.hom, h.inv⟩

end Symm

section Cell

variable {f g h : a ⟶ b} {k l : b ⟶ c} {f' g' h' : a' ⟶ b'} {k' l' : b' ⟶ c'}

instance [h : R.Obj a a'] : R.Hom (𝟙 a) (𝟙 a') :=
  ⟨R.id₁ h.out⟩

instance [hf : R.Hom f f'] [hk : R.Hom k k'] : R.Hom (f ≫ k) (f' ≫ k') :=
  ⟨R.comp₁ hf.out hk.out⟩

instance [hf : R.Hom f f'] : R.Cell (𝟙 f) (𝟙 f') :=
  ⟨R.id₂ hf.out⟩

instance {η : f ⟶ g} {θ : g ⟶ h} {η' : f' ⟶ g'} {θ' : g' ⟶ h'} [hη : R.Cell η η']
    [hθ : R.Cell θ θ'] : R.Cell (η ≫ θ) (η' ≫ θ') :=
  ⟨R.comp₂ hη.out hθ.out⟩

instance {η : k ⟶ l} {η' : k' ⟶ l'} [hf : R.Hom f f'] [hη : R.Cell η η'] :
    R.Cell (f ◁ η) (f' ◁ η') :=
  ⟨R.whiskerLeft hf.out hη.out⟩

instance {η : f ⟶ g} {η' : f' ⟶ g'} [hη : R.Cell η η'] [hk : R.Hom k k'] :
    R.Cell (η ▷ k) (η' ▷ k') :=
  ⟨R.whiskerRight hη.out hk.out⟩

instance {e : f ≅ g} {e' : f' ≅ g'} [he : R.Iso e e'] : R.Cell e.hom e'.hom :=
  ⟨he.hom⟩

instance {e : f ≅ g} {e' : f' ≅ g'} [he : R.Iso e e'] : R.Cell e.inv e'.inv :=
  ⟨he.inv⟩

end Cell

section Iso

variable {f g h : a ⟶ b} {k l : b ⟶ c} {m : c ⟶ d} {f' g' h' : a' ⟶ b'} {k' l' : b' ⟶ c'}
  {m' : c' ⟶ d'}

instance [hf : R.Hom f f'] : R.Iso (Iso.refl f) (Iso.refl f') :=
  ⟨R.id₂ hf.out, R.id₂ hf.out⟩

instance {e : f ≅ g} {e' : f' ≅ g'} [he : R.Iso e e'] : R.Iso e.symm e'.symm :=
  ⟨he.inv, he.hom⟩

instance {e : f ≅ g} {i : g ≅ h} {e' : f' ≅ g'} {i' : g' ≅ h'} [he : R.Iso e e']
    [hi : R.Iso i i'] : R.Iso (e ≪≫ i) (e' ≪≫ i') :=
  ⟨R.comp₂ he.hom hi.hom, R.comp₂ hi.inv he.inv⟩

instance {e : k ≅ l} {e' : k' ≅ l'} [hf : R.Hom f f'] [he : R.Iso e e'] :
    R.Iso (whiskerLeftIso f e) (whiskerLeftIso f' e') :=
  ⟨R.whiskerLeft hf.out he.hom, R.whiskerLeft hf.out he.inv⟩

instance {e : f ≅ g} {e' : f' ≅ g'} [he : R.Iso e e'] [hk : R.Hom k k'] :
    R.Iso (whiskerRightIso e k) (whiskerRightIso e' k') :=
  ⟨R.whiskerRight he.hom hk.out, R.whiskerRight he.inv hk.out⟩

instance [hf : R.Hom f f'] [hk : R.Hom k k'] [hm : R.Hom m m'] :
    R.Iso (α_ f k m) (α_ f' k' m') :=
  ⟨R.associator_hom hf.out hk.out hm.out, R.associator_inv hf.out hk.out hm.out⟩

instance [hf : R.Hom f f'] : R.Iso (λ_ f) (λ_ f') :=
  ⟨R.leftUnitor_hom hf.out, R.leftUnitor_inv hf.out⟩

instance [hf : R.Hom f f'] : R.Iso (ρ_ f) (ρ_ f') :=
  ⟨R.rightUnitor_hom hf.out, R.rightUnitor_inv hf.out⟩

end Iso

section Coherence

open BicategoricalCoherence

variable {f g h j : a ⟶ b} {k l : b ⟶ c} {m : c ⟶ d} {n : a ⟶ d} {o : b ⟶ b}
  {f' g' h' j' : a' ⟶ b'} {k' l' : b' ⟶ c'} {m' : c' ⟶ d'} {n' : a' ⟶ d'} {o' : b' ⟶ b'}

instance [R.Hom f f'] : R.Coh (.refl f) (.refl f') :=
  ⟨inferInstanceAs (R.Iso (Iso.refl f) (Iso.refl f'))⟩

instance {i : BicategoricalCoherence k l} {i' : BicategoricalCoherence k' l'} [R.Hom f f']
    [hi : R.Coh i i'] : R.Coh (.whiskerLeft f k l) (.whiskerLeft f' k' l') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (whiskerLeftIso f i.iso) (whiskerLeftIso f' i'.iso))⟩

instance {i : BicategoricalCoherence f g} {i' : BicategoricalCoherence f' g'} [hi : R.Coh i i']
    [R.Hom k k'] : R.Coh (.whiskerRight f g k) (.whiskerRight f' g' k') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (whiskerRightIso i.iso k) (whiskerRightIso i'.iso k'))⟩

instance {i : BicategoricalCoherence (𝟙 b) o} {i' : BicategoricalCoherence (𝟙 b') o'}
    [R.Hom f f'] [hi : R.Coh i i'] : R.Coh (tensorRight f o) (tensorRight f' o') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso ((ρ_ f).symm ≪≫ whiskerLeftIso f i.iso)
    ((ρ_ f').symm ≪≫ whiskerLeftIso f' i'.iso))⟩

instance {i : BicategoricalCoherence o (𝟙 b)} {i' : BicategoricalCoherence o' (𝟙 b')}
    [R.Hom f f'] [hi : R.Coh i i'] : R.Coh (tensorRight' f o) (tensorRight' f' o') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (whiskerLeftIso f i.iso ≪≫ ρ_ f) (whiskerLeftIso f' i'.iso ≪≫ ρ_ f'))⟩

instance {i : BicategoricalCoherence f g} {i' : BicategoricalCoherence f' g'} [R.Hom f f']
    [hi : R.Coh i i'] : R.Coh (left f g) (left f' g') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (λ_ f ≪≫ i.iso) (λ_ f' ≪≫ i'.iso))⟩

instance {i : BicategoricalCoherence f g} {i' : BicategoricalCoherence f' g'} [R.Hom g g']
    [hi : R.Coh i i'] : R.Coh (left' f g) (left' f' g') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (i.iso ≪≫ (λ_ g).symm) (i'.iso ≪≫ (λ_ g').symm))⟩

instance {i : BicategoricalCoherence f g} {i' : BicategoricalCoherence f' g'} [R.Hom f f']
    [hi : R.Coh i i'] : R.Coh (right f g) (right f' g') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (ρ_ f ≪≫ i.iso) (ρ_ f' ≪≫ i'.iso))⟩

instance {i : BicategoricalCoherence f g} {i' : BicategoricalCoherence f' g'} [R.Hom g g']
    [hi : R.Coh i i'] : R.Coh (right' f g) (right' f' g') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (i.iso ≪≫ (ρ_ g).symm) (i'.iso ≪≫ (ρ_ g').symm))⟩

instance {i : BicategoricalCoherence (f ≫ k ≫ m) n} {i' : BicategoricalCoherence (f' ≫ k' ≫ m') n'}
    [R.Hom f f'] [R.Hom k k'] [R.Hom m m'] [hi : R.Coh i i'] :
    R.Coh (assoc f k m n) (assoc f' k' m' n') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (α_ f k m ≪≫ i.iso) (α_ f' k' m' ≪≫ i'.iso))⟩

instance {i : BicategoricalCoherence n (f ≫ k ≫ m)} {i' : BicategoricalCoherence n' (f' ≫ k' ≫ m')}
    [R.Hom f f'] [R.Hom k k'] [R.Hom m m'] [hi : R.Coh i i'] :
    R.Coh (assoc' f k m n) (assoc' f' k' m' n') :=
  have := hi.out
  ⟨inferInstanceAs (R.Iso (i.iso ≪≫ (α_ f k m).symm) (i'.iso ≪≫ (α_ f' k' m').symm))⟩

instance {i : BicategoricalCoherence g h} {η : f ⟶ g} {θ : h ⟶ j}
    {i' : BicategoricalCoherence g' h'} {η' : f' ⟶ g'} {θ' : h' ⟶ j'} [R.Cell η η']
    [hi : R.Coh i i'] [R.Cell θ θ'] :
    R.Cell (η ⊗≫ θ) (η' ⊗≫ θ') :=
  have := hi.out
  inferInstanceAs (R.Cell (η ≫ i.iso.hom ≫ θ) (η' ≫ i'.iso.hom ≫ θ'))

instance {i : BicategoricalCoherence g h} {e : f ≅ g} {l : h ≅ j}
    {i' : BicategoricalCoherence g' h'} {e' : f' ≅ g'} {l' : h' ≅ j'} [R.Iso e e']
    [hi : R.Coh i i'] [R.Iso l l'] :
    R.Iso (e ≪⊗≫ l) (e' ≪⊗≫ l') :=
  have := hi.out
  inferInstanceAs (R.Iso (e ≪≫ i.iso ≪≫ l) (e' ≪≫ i'.iso ≪≫ l'))

end Coherence

end CellRelation

end FurtherTheorems
