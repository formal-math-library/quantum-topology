import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Interchange
import Mathlib.Combinatorics.Quiver.Subquiver

/-!
# Cells of linear Gray categories without their ends

The laws of a linear Gray category say that cells with different but equal ends agree.  Here a
1-morphism or 2-morphism is considered together with its ends, so that these laws become
equations between elements of one type, tensoring with an object becomes a function on all
cells, and an equation between composites can be moved along equalities of its factors.

## Main definitions

* `arr f`, `cell θ`: a 1-morphism and a 2-morphism with their ends.
* `leftArr`, `rightArr`, `leftCell`, `rightCell`: tensoring with an object, on all cells.
* `cross F G`, `crossInv F G`: the interchange of two 1-morphisms and its inverse.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

section Bicategory

variable {B : Type*} [Bicategory B]

/-- A 1-morphism with its ends. -/
abbrev arr {a b : B} (f : a ⟶ b) : Quiver.Total B := ⟨a, b, f⟩

variable (B) in
/-- The 2-morphisms of a bicategory with their ends. -/
structure Cell where
  /-- The source object. -/
  src : B
  /-- The target object. -/
  tgt : B
  /-- The source 1-morphism. -/
  dom : src ⟶ tgt
  /-- The target 1-morphism. -/
  cod : src ⟶ tgt
  /-- The 2-morphism. -/
  hom : dom ⟶ cod

/-- A 2-morphism with its ends. -/
abbrev cell {a b : B} {f g : a ⟶ b} (θ : f ⟶ g) : Cell B := ⟨a, b, f, g, θ⟩

/-- The identity of an object, with its ends. -/
def idArr (a : B) : Quiver.Total B := arr (𝟙 a)

/-- The identity of a 1-morphism, with its ends. -/
def idCell (p : Quiver.Total B) : Cell B := cell (𝟙 p.hom)

variable {a b c a' b' c' : B}

@[simp]
theorem arr_id (a : B) : arr (𝟙 a) = idArr a := rfl

@[simp]
theorem cell_id (f : a ⟶ b) : cell (𝟙 f) = idCell (arr f) := rfl

/-- Parallel 1-morphisms that agree with their ends are equal. -/
theorem eq_of_arr {f g : a ⟶ b} (h : arr f = arr g) : f = g := by
  cases h; rfl

/-- Parallel 2-morphisms that agree with their ends are equal. -/
theorem eq_of_cell {f g : a ⟶ b} {θ η : f ⟶ g} (h : cell θ = cell η) : θ = η := by
  cases h; rfl

/-- Equal 1-morphisms agree with their ends. -/
theorem arr_eq_of_heq {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f f') :
    arr f = arr f' := by
  subst ha hb; cases h; rfl

/-- Equal 2-morphisms agree with their ends. -/
theorem cell_eq_of_heq {f g : a ⟶ b} {f' g' : a' ⟶ b'} {θ : f ⟶ g} {θ' : f' ⟶ g'}
    (hf : arr f = arr f') (hg : arr g = arr g') (h : HEq θ θ') : cell θ = cell θ' := by
  cases hf; cases hg; cases h; rfl

/-- Composites of equal 1-morphisms are equal. -/
theorem arr_comp {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : arr f = arr f')
    (hg : arr g = arr g') : arr (f ≫ g) = arr (f' ≫ g') := by
  cases hf; cases hg; rfl

/-- Vertical composites of equal 2-morphisms are equal. -/
theorem cell_comp {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} {θ : f ⟶ g} {η : g ⟶ h} {θ' : f' ⟶ g'}
    {η' : g' ⟶ h'} (hθ : cell θ = cell θ') (hη : cell η = cell η') :
    cell (θ ≫ η) = cell (θ' ≫ η') := by
  cases hθ; cases hη; rfl

/-- Left whiskerings of equal cells are equal. -/
theorem cell_whiskerLeft {f : a ⟶ b} {f' : a' ⟶ b'} {g h : b ⟶ c} {g' h' : b' ⟶ c'} {θ : g ⟶ h}
    {θ' : g' ⟶ h'} (hf : arr f = arr f') (hθ : cell θ = cell θ') :
    cell (f ◁ θ) = cell (f' ◁ θ') := by
  cases hf; cases hθ; rfl

/-- Right whiskerings of equal cells are equal. -/
theorem cell_whiskerRight {f g : a ⟶ b} {f' g' : a' ⟶ b'} {h : b ⟶ c} {h' : b' ⟶ c'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} (hθ : cell θ = cell θ') (hh : arr h = arr h') :
    cell (θ ▷ h) = cell (θ' ▷ h') := by
  cases hθ; cases hh; rfl

/-- Inverses of equal 2-morphisms are equal. -/
theorem cell_inv {f g : a ⟶ b} {f' g' : a' ⟶ b'} {e : f ≅ g} {e' : f' ≅ g'}
    (h : cell e.hom = cell e'.hom) : cell e.inv = cell e'.inv := by
  obtain ⟨hom, inv, h₁, h₂⟩ := e
  cases h
  exact congrArg cell ((cancel_epi e'.hom).1 (h₁.trans e'.hom_inv_id.symm))

/-- A 1-morphism read between equal objects. -/
def castArr (f : a ⟶ b) (ha : a = a') (hb : b = b') : a' ⟶ b' := by
  subst ha hb; exact f

@[simp]
theorem arr_castArr (f : a ⟶ b) (ha : a = a') (hb : b = b') : arr (castArr f ha hb) = arr f := by
  subst ha hb; rfl

/-- A 2-morphism read between equal 1-morphisms. -/
def castCell {f g : a ⟶ b} {f' g' : a' ⟶ b'} (θ : f ⟶ g) (hf : arr f = arr f')
    (hg : arr g = arr g') : f' ⟶ g' := by
  cases hf; cases hg; exact θ

@[simp]
theorem cell_castCell {f g : a ⟶ b} {f' g' : a' ⟶ b'} (θ : f ⟶ g) (hf : arr f = arr f')
    (hg : arr g = arr g') : cell (castCell θ hf hg) = cell θ := by
  cases hf; cases hg; rfl

/-- An invertible 2-morphism read between equal 1-morphisms. -/
def castIso {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g) (hf : arr f = arr f')
    (hg : arr g = arr g') : f' ≅ g' := by
  cases hf; cases hg; exact e

@[simp]
theorem cell_castIso_hom {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g) (hf : arr f = arr f')
    (hg : arr g = arr g') : cell (castIso e hf hg).hom = cell e.hom := by
  cases hf; cases hg; rfl

@[simp]
theorem cell_castIso_inv {f g : a ⟶ b} {f' g' : a' ⟶ b'} (e : f ≅ g) (hf : arr f = arr f')
    (hg : arr g = arr g') : cell (castIso e hf hg).inv = cell e.inv := by
  cases hf; cases hg; rfl

/-- A transport changes nothing. -/
@[simp high]
theorem cell_eqToHom_comp {f g h : a ⟶ b} (e : f = g) (θ : g ⟶ h) :
    cell (eqToHom e ≫ θ) = cell θ := by
  subst e; rw [eqToHom_refl, Category.id_comp]

/-- A transport changes nothing. -/
@[simp high]
theorem cell_comp_eqToHom {f g h : a ⟶ b} (θ : f ⟶ g) (e : g = h) :
    cell (θ ≫ eqToHom e) = cell θ := by
  subst e; rw [eqToHom_refl, Category.comp_id]

/-- A transport is an identity. -/
@[simp]
theorem cell_eqToHom {f g : a ⟶ b} (e : f = g) : cell (eqToHom e) = idCell (arr f) := by
  subst e; rfl

/-! ### Composition as a function on all cells -/

/-- The composite of two 1-morphisms; the first one if they cannot be composed. -/
noncomputable def hcomp (p q : Quiver.Total B) : Quiver.Total B :=
  open Classical in
  if h : ∃ (c : B) (g : p.right ⟶ c), arr g = q then arr (p.hom ≫ h.choose_spec.choose) else p

/-- The vertical composite of two 2-morphisms; the first one if they cannot be composed. -/
noncomputable def vcomp (θ η : Cell B) : Cell B :=
  open Classical in
  if h : ∃ (g : θ.src ⟶ θ.tgt) (η' : θ.cod ⟶ g), cell η' = η then
    cell (θ.hom ≫ h.choose_spec.choose) else θ

/-- Whiskering on the left; the 2-morphism itself if this is not possible. -/
noncomputable def lwhisker (p : Quiver.Total B) (θ : Cell B) : Cell B :=
  open Classical in
  if h : ∃ (c : B) (g g' : p.right ⟶ c) (η : g ⟶ g'), cell η = θ then
    cell (p.hom ◁ h.choose_spec.choose_spec.choose_spec.choose) else θ

/-- Whiskering on the right; the 2-morphism itself if this is not possible. -/
noncomputable def rwhisker (θ : Cell B) (p : Quiver.Total B) : Cell B :=
  open Classical in
  if h : ∃ (c : B) (g : θ.tgt ⟶ c), arr g = p then cell (θ.hom ▷ h.choose_spec.choose) else θ

@[simp]
theorem arr_comp_eq (f : a ⟶ b) (g : b ⟶ c) : arr (f ≫ g) = hcomp (arr f) (arr g) := by
  have h : ∃ (d : B) (g' : (arr f).right ⟶ d), arr g' = arr g := ⟨c, g, rfl⟩
  rw [hcomp, dif_pos h]
  exact arr_comp rfl h.choose_spec.choose_spec.symm

@[simp]
theorem cell_comp_eq {f g h : a ⟶ b} (θ : f ⟶ g) (η : g ⟶ h) :
    cell (θ ≫ η) = vcomp (cell θ) (cell η) := by
  have h : ∃ (g' : (cell θ).src ⟶ (cell θ).tgt) (η' : (cell θ).cod ⟶ g'), cell η' = cell η :=
    ⟨_, η, rfl⟩
  rw [vcomp, dif_pos h]
  exact cell_comp rfl h.choose_spec.choose_spec.symm

@[simp]
theorem cell_whiskerLeft_eq (f : a ⟶ b) {g h : b ⟶ c} (θ : g ⟶ h) :
    cell (f ◁ θ) = lwhisker (arr f) (cell θ) := by
  have h : ∃ (d : B) (g g' : (arr f).right ⟶ d) (η : g ⟶ g'), cell η = cell θ :=
    ⟨_, _, _, θ, rfl⟩
  rw [lwhisker, dif_pos h]
  exact cell_whiskerLeft rfl h.choose_spec.choose_spec.choose_spec.choose_spec.symm

@[simp]
theorem cell_whiskerRight_eq {f g : a ⟶ b} (θ : f ⟶ g) (h : b ⟶ c) :
    cell (θ ▷ h) = rwhisker (cell θ) (arr h) := by
  have h : ∃ (d : B) (g : (cell θ).tgt ⟶ d), arr g = arr h := ⟨_, h, rfl⟩
  rw [rwhisker, dif_pos h]
  exact cell_whiskerRight rfl h.choose_spec.choose_spec.symm

/-- The exchange of two composites of 2-morphisms side by side. -/
theorem vcomp_exchange {A A' E E' : Cell B} (hA : arr A.cod = arr A'.dom)
    (hE : arr E.cod = arr E'.dom) (h : A.tgt = E.src) :
    vcomp (rwhisker (vcomp A A') (arr E.dom)) (lwhisker (arr A'.cod) (vcomp E E')) =
      vcomp (rwhisker A (arr E.dom)) (vcomp (lwhisker (arr A.cod) E)
        (vcomp (rwhisker A' (arr E.cod)) (lwhisker (arr A'.cod) E'))) := by
  obtain ⟨a, b, p, q, α⟩ := A
  obtain ⟨a', b', q', r, α'⟩ := A'
  obtain ⟨c, d, s, t, β⟩ := E
  obtain ⟨c', d', t', u, β'⟩ := E'
  cases hA; cases hE; cases h
  simp only [← cell_comp_eq, ← cell_whiskerRight_eq, ← cell_whiskerLeft_eq]
  congr 1
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc]

/-- Composition of 2-morphisms is associative. -/
theorem vcomp_assoc {A E F : Cell B} (h : arr A.cod = arr E.dom) (h' : arr E.cod = arr F.dom) :
    vcomp (vcomp A E) F = vcomp A (vcomp E F) := by
  obtain ⟨a, b, p, q, α⟩ := A
  obtain ⟨a', b', q', r, β⟩ := E
  obtain ⟨a'', b'', r', s, γ⟩ := F
  cases h; cases h'
  simp only [← cell_comp_eq, Category.assoc]

/-- An identity may be dropped at the end of a composite. -/
@[simp]
theorem vcomp_id (θ : Cell B) (p : Quiver.Total B) : vcomp θ (idCell p) = θ := by
  by_cases h : ∃ (g' : θ.src ⟶ θ.tgt) (η' : θ.cod ⟶ g'), cell η' = idCell p
  · obtain ⟨g', η', hη⟩ := id h
    obtain ⟨s, t, d, e, θ⟩ := θ
    obtain ⟨a, b, f⟩ := p
    cases hη
    exact (cell_comp_eq θ (𝟙 e)).symm.trans (congrArg cell (Category.comp_id θ))
  · rw [vcomp, dif_neg h]

/-- 2-morphisms between the legs of squares commute with them if equal ones do. -/
theorem legsComm_of_cell {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂} {t : v ⟶ v₂} {d e d' e' : B}
    {y : d ⟶ e} {y' : d' ⟶ e'} {p p₂ : d ⟶ d'} {q q₂ : e ⟶ e'} {n₁ : p ≫ y' ≅ y ≫ q}
    {m₁ : p₂ ≫ y' ≅ y ≫ q₂} {s₁ : p ⟶ p₂} {t₁ : q ⟶ q₂} (h : LegsComm n m s t)
    (hx : arr x = arr y) (hx' : arr x' = arr y') (hn : cell n.hom = cell n₁.hom)
    (hm : cell m.hom = cell m₁.hom) (hs : cell s = cell s₁) (ht : cell t = cell t₁) :
    LegsComm n₁ m₁ s₁ t₁ := by
  cases hs; cases ht; cases hx; cases hx'
  obtain rfl := Iso.ext (eq_of_cell hn)
  obtain rfl := Iso.ext (eq_of_cell hm)
  exact h

section Strict

variable [Strict B]

/-- A transport of objects changes nothing. -/
@[simp high]
theorem arr_eqToHom_comp (h : a = b) (f : b ⟶ c) : arr (eqToHom h ≫ f) = arr f := by
  subst h; rw [eqToHom_refl, Strict.id_comp]

/-- A transport of objects changes nothing. -/
@[simp high]
theorem arr_comp_eqToHom (f : a ⟶ b) (h : b = c) : arr (f ≫ eqToHom h) = arr f := by
  subst h; rw [eqToHom_refl, Strict.comp_id]

/-- Associators change nothing. -/
@[simp high]
theorem cell_associator_hom_comp {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {p : a ⟶ d}
    (θ : f ≫ g ≫ h ⟶ p) : cell ((α_ f g h).hom ≫ θ) = cell θ := by
  rw [Strict.associator_eqToIso, eqToIso.hom, cell_eqToHom_comp]

/-- Associators change nothing. -/
@[simp high]
theorem cell_associator_inv_comp {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {p : a ⟶ d}
    (θ : (f ≫ g) ≫ h ⟶ p) : cell ((α_ f g h).inv ≫ θ) = cell θ := by
  rw [Strict.associator_eqToIso, eqToIso.inv, cell_eqToHom_comp]

/-- Associators change nothing. -/
@[simp high]
theorem cell_comp_associator_hom {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {p : a ⟶ d}
    (θ : p ⟶ (f ≫ g) ≫ h) : cell (θ ≫ (α_ f g h).hom) = cell θ := by
  rw [Strict.associator_eqToIso, eqToIso.hom, cell_comp_eqToHom]

/-- Associators change nothing. -/
@[simp high]
theorem cell_comp_associator_inv {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {p : a ⟶ d}
    (θ : p ⟶ f ≫ g ≫ h) : cell (θ ≫ (α_ f g h).inv) = cell θ := by
  rw [Strict.associator_eqToIso, eqToIso.inv, cell_comp_eqToHom]

/-- Whiskering with an identity changes nothing. -/
@[simp]
theorem lwhisker_id (a : B) (θ : Cell B) : lwhisker (idArr a) θ = θ := by
  by_cases h : ∃ (c : B) (g g' : a ⟶ c) (η : g ⟶ g'), cell η = θ
  · obtain ⟨c, g, g', η, rfl⟩ := h
    rw [← arr_id, ← cell_whiskerLeft_eq, id_whiskerLeft, Strict.leftUnitor_eqToIso,
      Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, cell_eqToHom_comp, cell_comp_eqToHom]
  · exact dif_neg h

/-- Whiskering with an identity changes nothing. -/
@[simp]
theorem rwhisker_id (θ : Cell B) (b : B) : rwhisker θ (idArr b) = θ := by
  by_cases h : ∃ (c : B) (g : θ.tgt ⟶ c), arr g = idArr b
  · obtain ⟨c, g, hg⟩ := id h
    obtain ⟨s, t, d, e, θ⟩ := θ
    cases hg
    rw [← arr_id, ← cell_whiskerRight_eq, whiskerRight_id, Strict.rightUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, cell_eqToHom_comp, cell_comp_eqToHom]
  · rw [rwhisker, dif_neg h]

/-- Composing with an identity changes nothing. -/
@[simp]
theorem hcomp_id (p : Quiver.Total B) (b : B) : hcomp p (idArr b) = p := by
  by_cases h : ∃ (c : B) (g : p.right ⟶ c), arr g = idArr b
  · obtain ⟨c, g, hg⟩ := id h
    obtain ⟨s, t, p⟩ := p
    cases hg
    rw [← arr_id, ← arr_comp_eq, Strict.comp_id]
  · rw [hcomp, dif_neg h]

/-- Whiskering with a composite on the right. -/
theorem rwhisker_hcomp {A : Cell B} {p q : Quiver.Total B} (h : A.tgt = p.left)
    (h' : p.right = q.left) : rwhisker A (hcomp p q) = rwhisker (rwhisker A p) q := by
  obtain ⟨a, b, f, g, α⟩ := A
  obtain ⟨c, d, p⟩ := p
  obtain ⟨e, x, q⟩ := q
  cases h; cases h'
  simp only [← arr_comp_eq, ← cell_whiskerRight_eq, whiskerRight_comp, cell_associator_inv_comp,
    cell_comp_associator_hom]

/-- Whiskering with a composite on the left. -/
theorem lwhisker_hcomp {A : Cell B} {p q : Quiver.Total B} (h : p.right = q.left)
    (h' : q.right = A.src) : lwhisker (hcomp p q) A = lwhisker p (lwhisker q A) := by
  obtain ⟨a, b, f, g, α⟩ := A
  obtain ⟨c, d, p⟩ := p
  obtain ⟨e, x, q⟩ := q
  cases h; cases h'
  simp only [← arr_comp_eq, ← cell_whiskerLeft_eq, comp_whiskerLeft, cell_associator_hom_comp,
    cell_comp_associator_inv]

omit [Strict B] in
/-- An invertible 2-morphism between equal 1-morphisms that is its own square is an identity. -/
theorem cell_eq_id_of_idempotent {f g : a ⟶ b} (e : f ≅ g) (h : f = g)
    (he : vcomp (cell e.hom) (cell e.hom) = cell e.hom) : cell e.hom = idCell (arr f) := by
  subst h
  rw [← cell_comp_eq] at he
  exact congrArg cell ((cancel_epi e.hom).1 ((eq_of_cell he).trans (Category.comp_id _).symm))

/-- Associators are identities. -/
@[simp]
theorem cell_associator_hom {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cell (α_ f g h).hom = idCell (arr ((f ≫ g) ≫ h)) := by
  rw [Strict.associator_eqToIso, eqToIso.hom, cell_eqToHom]

/-- Associators are identities. -/
@[simp]
theorem cell_associator_inv {d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    cell (α_ f g h).inv = idCell (arr (f ≫ g ≫ h)) := by
  rw [Strict.associator_eqToIso, eqToIso.inv, cell_eqToHom]

end Strict

end Bicategory

variable {k : Type w} [Field k]

section Functor

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- A strict 2-functor on all 1-morphisms. -/
def mapArr (F : LinearTwoFun B C f) (p : Quiver.Total B) : Quiver.Total C :=
  arr ((F.map p.left p.right).obj p.hom)

/-- A strict 2-functor on all 2-morphisms. -/
def mapCell (F : LinearTwoFun B C f) (θ : Cell B) : Cell C :=
  cell ((F.map θ.src θ.tgt).map θ.hom)

/-- The value of a 2-functor at a 1-morphism. -/
@[simp]
theorem arr_map {a b : B} (p : a ⟶ b) : arr ((F.map a b).obj p) = mapArr F (arr p) := rfl

/-- The value of a 2-functor at a 2-morphism. -/
@[simp]
theorem cell_map {a b : B} {p q : a ⟶ b} (θ : p ⟶ q) :
    cell ((F.map a b).map θ) = mapCell F (cell θ) := rfl

/-- The identification of the 1-endomorphisms of equal objects changes nothing. -/
@[simp]
theorem arr_castEnd {a b : B} (h : a = b) (p : a ⟶ a) : arr ((castEnd h).obj p) = arr p := by
  subst h; rfl

/-- The identification of the 2-morphisms at equal objects changes nothing. -/
@[simp]
theorem cell_castEnd {a b : B} (h : a = b) {p q : a ⟶ a} (θ : p ⟶ q) :
    cell ((castEnd h).map θ) = cell θ := by
  subst h; rfl

/-- The identification of the 1-morphisms between equal objects changes nothing. -/
@[simp]
theorem arr_castHom {a b a' b' : B} (ha : a = a') (hb : b = b') (p : a ⟶ b) :
    arr ((ShortProofs.HigherFusion.WittBimodule.castHom ha hb).obj p) = arr p := by
  subst ha hb; rfl

/-- The identification of the 2-morphisms between equal objects changes nothing. -/
@[simp]
theorem cell_castHom {a b a' b' : B} (ha : a = a') (hb : b = b') {p q : a ⟶ b} (θ : p ⟶ q) :
    cell ((ShortProofs.HigherFusion.WittBimodule.castHom ha hb).map θ) = cell θ := by
  subst ha hb; rfl

/-- Equal functors have equal values at a 2-morphism. -/
theorem cell_of_heq {A : Type*} [Category A] {x y x' y' : B} {Q : A ⥤ (x ⟶ y)}
    {Q' : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : HEq Q Q') {p q : A} (θ : p ⟶ q) :
    cell (Q.map θ) = cell (Q'.map θ) := by
  subst hx hy; cases h; rfl

/-- Equal functors have equal values at an object. -/
theorem arr_of_heq {A : Type*} [Category A] {x y x' y' : B} {Q : A ⥤ (x ⟶ y)}
    {Q' : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : HEq Q Q') (p : A) :
    arr (Q.obj p) = arr (Q'.obj p) := by
  subst hx hy; cases h; rfl

end Functor

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- Tensoring all 1-morphisms on the left with an object. -/
def leftArr (x : D.hom i j) (p : Quiver.Total (D.hom j l)) : Quiver.Total (D.hom i l) :=
  mapArr (D.left x) p

/-- Tensoring all 1-morphisms on the right with an object. -/
def rightArr (y : D.hom j l) (p : Quiver.Total (D.hom i j)) : Quiver.Total (D.hom i l) :=
  mapArr (D.right y) p

/-- Tensoring all 2-morphisms on the left with an object. -/
def leftCell (x : D.hom i j) (θ : Cell (D.hom j l)) : Cell (D.hom i l) :=
  mapCell (D.left x) θ

/-- Tensoring all 2-morphisms on the right with an object. -/
def rightCell (y : D.hom j l) (θ : Cell (D.hom i j)) : Cell (D.hom i l) :=
  mapCell (D.right y) θ

/-- The interchange of two 1-morphisms. -/
def cross (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) : Cell (D.hom i l) :=
  cell (D.interchange p.hom q.hom).hom

/-- The inverse of the interchange of two 1-morphisms. -/
def crossInv (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l)) : Cell (D.hom i l) :=
  cell (D.interchange p.hom q.hom).inv

@[simp]
theorem mapArr_left (x : D.hom i j) (p : Quiver.Total (D.hom j l)) :
    mapArr (D.left x) p = leftArr D x p := rfl

@[simp]
theorem mapArr_right (y : D.hom j l) (p : Quiver.Total (D.hom i j)) :
    mapArr (D.right y) p = rightArr D y p := rfl

@[simp]
theorem mapCell_left (x : D.hom i j) (θ : Cell (D.hom j l)) :
    mapCell (D.left x) θ = leftCell D x θ := rfl

@[simp]
theorem mapCell_right (y : D.hom j l) (θ : Cell (D.hom i j)) :
    mapCell (D.right y) θ = rightCell D y θ := rfl

@[simp]
theorem arr_dom_leftCell (x : D.hom i j) (θ : Cell (D.hom j l)) :
    arr (leftCell D x θ).dom = leftArr D x (arr θ.dom) := rfl

@[simp]
theorem arr_cod_leftCell (x : D.hom i j) (θ : Cell (D.hom j l)) :
    arr (leftCell D x θ).cod = leftArr D x (arr θ.cod) := rfl

@[simp]
theorem arr_dom_rightCell (y : D.hom j l) (θ : Cell (D.hom i j)) :
    arr (rightCell D y θ).dom = rightArr D y (arr θ.dom) := rfl

@[simp]
theorem arr_cod_rightCell (y : D.hom j l) (θ : Cell (D.hom i j)) :
    arr (rightCell D y θ).cod = rightArr D y (arr θ.cod) := rfl

@[simp]
theorem cell_interchange_hom {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    cell (D.interchange f g).hom = cross D (arr f) (arr g) := rfl

@[simp]
theorem cell_interchange_inv {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    cell (D.interchange f g).inv = crossInv D (arr f) (arr g) := rfl

@[simp]
theorem leftArr_id (x : D.hom i j) (b : D.hom j l) : leftArr D x (idArr b) = idArr (D.tensor x b) :=
  congrArg arr ((D.left x).map_id b)

@[simp]
theorem rightArr_id (y : D.hom j l) (a : D.hom i j) :
    rightArr D y (idArr a) = idArr (D.tensor a y) :=
  congrArg arr ((D.right y).map_id a)

@[simp]
theorem leftCell_id (x : D.hom i j) (p : Quiver.Total (D.hom j l)) :
    leftCell D x (idCell p) = idCell (leftArr D x p) :=
  congrArg cell (((D.left x).map _ _).map_id p.hom)

@[simp]
theorem rightCell_id (y : D.hom j l) (p : Quiver.Total (D.hom i j)) :
    rightCell D y (idCell p) = idCell (rightArr D y p) :=
  congrArg cell (((D.right y).map _ _).map_id p.hom)

/-- Tensoring a composite on the left. -/
theorem leftArr_hcomp (x : D.hom i j) {a b c : D.hom j l} (f : a ⟶ b) (g : b ⟶ c) :
    leftArr D x (hcomp (arr f) (arr g)) = hcomp (leftArr D x (arr f)) (leftArr D x (arr g)) := by
  rw [← arr_comp_eq]
  exact (congrArg arr ((D.left x).map_comp f g)).trans (arr_comp_eq _ _)

/-- Tensoring a composite on the right. -/
theorem rightArr_hcomp (y : D.hom j l) {a b c : D.hom i j} (f : a ⟶ b) (g : b ⟶ c) :
    rightArr D y (hcomp (arr f) (arr g)) = hcomp (rightArr D y (arr f)) (rightArr D y (arr g)) := by
  rw [← arr_comp_eq]
  exact (congrArg arr ((D.right y).map_comp f g)).trans (arr_comp_eq _ _)

/-! ### Tensoring twice -/

/-- Tensoring on the left with a unit. -/
@[simp]
theorem leftArr_unit (p : Quiver.Total (D.hom i j)) : leftArr D (D.unit i) p = p :=
  arr_of_heq (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) p.hom

/-- Tensoring on the right with a unit. -/
@[simp]
theorem rightArr_unit (p : Quiver.Total (D.hom i j)) : rightArr D (D.unit j) p = p :=
  arr_of_heq (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) p.hom

/-- Tensoring twice on the left. -/
@[simp]
theorem leftArr_leftArr (x : D.hom i j) (y : D.hom j l) (p : Quiver.Total (D.hom l m)) :
    leftArr D x (leftArr D y p) = leftArr D (D.tensor x y) p :=
  arr_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor x y _ _) p.hom

/-- Tensoring twice on the right. -/
@[simp]
theorem rightArr_rightArr (x : D.hom j l) (y : D.hom l m) (p : Quiver.Total (D.hom i j)) :
    rightArr D y (rightArr D x p) = rightArr D (D.tensor x y) p :=
  arr_of_heq (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor x y _ _) p.hom

/-- Tensoring on both sides. -/
theorem leftArr_rightArr (x : D.hom i j) (y : D.hom l m) (p : Quiver.Total (D.hom j l)) :
    leftArr D x (rightArr D y p) = rightArr D y (leftArr D x p) :=
  arr_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right x y _ _) p.hom

/-- Tensoring on the left with a unit. -/
@[simp]
theorem leftCell_unit (θ : Cell (D.hom i j)) : leftCell D (D.unit i) θ = θ :=
  cell_of_heq (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) θ.hom

/-- Tensoring on the right with a unit. -/
@[simp]
theorem rightCell_unit (θ : Cell (D.hom i j)) : rightCell D (D.unit j) θ = θ :=
  cell_of_heq (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) θ.hom

/-- Tensoring twice on the left. -/
@[simp]
theorem leftCell_leftCell (x : D.hom i j) (y : D.hom j l) (θ : Cell (D.hom l m)) :
    leftCell D x (leftCell D y θ) = leftCell D (D.tensor x y) θ :=
  cell_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_tensor x y _ _) θ.hom

/-- Tensoring twice on the right. -/
@[simp]
theorem rightCell_rightCell (x : D.hom j l) (y : D.hom l m) (θ : Cell (D.hom i j)) :
    rightCell D y (rightCell D x θ) = rightCell D (D.tensor x y) θ :=
  cell_of_heq (D.tensor_assoc _ _ _) (D.tensor_assoc _ _ _) (D.right_tensor x y _ _) θ.hom

/-- Tensoring on both sides. -/
theorem leftCell_rightCell (x : D.hom i j) (y : D.hom l m) (θ : Cell (D.hom j l)) :
    leftCell D x (rightCell D y θ) = rightCell D y (leftCell D x θ) :=
  cell_of_heq (D.tensor_assoc _ _ _).symm (D.tensor_assoc _ _ _).symm (D.left_right x y _ _) θ.hom

/-! ### Interchanges -/

/-- Tensoring an interchange on the left. -/
@[simp]
theorem leftCell_cross (x : D.hom i j) (p : Quiver.Total (D.hom j l))
    (q : Quiver.Total (D.hom l m)) :
    leftCell D x (cross D p q) = cross D (leftArr D x p) q := by
  refine cell_eq_of_heq ?_ ?_ (D.left_interchange x p.hom q.hom)
  · refine (congrArg arr ((D.left x).map_comp _ _)).trans (arr_comp ?_ ?_)
    · exact leftArr_rightArr D x q.left p
    · exact leftArr_leftArr D x p.right q
  · refine (congrArg arr ((D.left x).map_comp _ _)).trans (arr_comp ?_ ?_)
    · exact leftArr_leftArr D x p.left q
    · exact leftArr_rightArr D x q.right p

/-- Tensoring an interchange on the right. -/
@[simp]
theorem rightCell_cross (y : D.hom l m) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom j l)) :
    rightCell D y (cross D p q) = cross D p (rightArr D y q) := by
  refine cell_eq_of_heq ?_ ?_ (D.right_interchange y p.hom q.hom)
  · refine (congrArg arr ((D.right y).map_comp _ _)).trans (arr_comp ?_ ?_)
    · exact rightArr_rightArr D q.left y p
    · exact (leftArr_rightArr D p.right y q).symm
  · refine (congrArg arr ((D.right y).map_comp _ _)).trans (arr_comp ?_ ?_)
    · exact (leftArr_rightArr D p.left y q).symm
    · exact rightArr_rightArr D q.right y p

/-- An object in the middle of an interchange. -/
theorem cross_middle (c : D.hom j l) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom l m)) :
    cross D (rightArr D c p) q = cross D p (leftArr D c q) := by
  refine cell_eq_of_heq ?_ ?_ (D.middle_interchange c p.hom q.hom)
  · refine arr_comp ?_ ?_
    · exact rightArr_rightArr D c q.left p
    · exact (leftArr_leftArr D p.right c q).symm
  · refine arr_comp ?_ ?_
    · exact (leftArr_leftArr D p.left c q).symm
    · exact rightArr_rightArr D c q.right p

/-- Equal interchanges have equal inverses. -/
theorem crossInv_eq {p : Quiver.Total (D.hom i j)} {q : Quiver.Total (D.hom j l)}
    {p' : Quiver.Total (D.hom i m)} {q' : Quiver.Total (D.hom m l)}
    (h : cross D p q = cross D p' q') : crossInv D p q = crossInv D p' q' :=
  cell_inv h

/-- Tensoring an inverse interchange on the left. -/
@[simp]
theorem leftCell_crossInv (x : D.hom i j) (p : Quiver.Total (D.hom j l))
    (q : Quiver.Total (D.hom l m)) :
    leftCell D x (crossInv D p q) = crossInv D (leftArr D x p) q :=
  cell_inv (e := ((D.left x).map _ _).mapIso (D.interchange p.hom q.hom)) (leftCell_cross D x p q)

/-- Tensoring an inverse interchange on the right. -/
@[simp]
theorem rightCell_crossInv (y : D.hom l m) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom j l)) :
    rightCell D y (crossInv D p q) = crossInv D p (rightArr D y q) :=
  cell_inv (e := ((D.right y).map _ _).mapIso (D.interchange p.hom q.hom))
    (rightCell_cross D y p q)

/-- An object in the middle of an inverse interchange. -/
theorem crossInv_middle (c : D.hom j l) (p : Quiver.Total (D.hom i j))
    (q : Quiver.Total (D.hom l m)) :
    crossInv D (rightArr D c p) q = crossInv D p (leftArr D c q) :=
  crossInv_eq D (cross_middle D c p q)

/-- The interchange with a composite of second 1-morphisms. -/
theorem cross_comp_right {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') : cross D (arr f) (hcomp (arr g) (arr g')) =
      vcomp (rwhisker (cross D (arr f) (arr g)) (leftArr D a' (arr g')))
        (lwhisker (leftArr D a (arr g)) (cross D (arr f) (arr g'))) := by
  rw [← arr_comp_eq]
  refine (congrArg cell (D.interchange_comp_right f g g')).trans ?_
  simp

/-- The interchange with a composite of first 1-morphisms. -/
theorem cross_comp_left {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') : cross D (hcomp (arr f) (arr f')) (arr g) =
      vcomp (lwhisker (rightArr D b (arr f)) (cross D (arr f') (arr g)))
        (rwhisker (cross D (arr f) (arr g)) (rightArr D b' (arr f'))) := by
  rw [← arr_comp_eq]
  refine (congrArg cell (D.interchange_comp_left f f' g)).trans ?_
  simp

/-- The inverse interchange with a composite of second 1-morphisms. -/
theorem crossInv_comp_right {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b')
    (g' : b' ⟶ b'') : crossInv D (arr f) (hcomp (arr g) (arr g')) =
      vcomp (lwhisker (leftArr D a (arr g)) (crossInv D (arr f) (arr g')))
        (rwhisker (crossInv D (arr f) (arr g)) (leftArr D a' (arr g'))) := by
  rw [← arr_comp_eq]
  let e : ((D.right b).map a a').obj f ≫ ((D.left a').map b b'').obj (g ≫ g') ≅
      ((D.left a).map b b'').obj (g ≫ g') ≫ ((D.right b'').map a a').obj f :=
    eqToIso (by rw [(D.left a').map_comp]) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (D.interchange f g) (((D.left a').map b' b'').obj g') ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (((D.left a).map b b').obj g) (D.interchange f g') ≪≫ (α_ _ _ _).symm ≪≫
      eqToIso (by rw [(D.left a).map_comp])
  have he : D.interchange f (g ≫ g') = e := Iso.ext (D.interchange_comp_right f g g')
  refine (congrArg (fun e => cell e.inv) he).trans ?_
  simp [e]

/-- The inverse interchange with a composite of first 1-morphisms. -/
theorem crossInv_comp_left {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (f' : a' ⟶ a'')
    (g : b ⟶ b') : crossInv D (hcomp (arr f) (arr f')) (arr g) =
      vcomp (rwhisker (crossInv D (arr f) (arr g)) (rightArr D b' (arr f')))
        (lwhisker (rightArr D b (arr f)) (crossInv D (arr f') (arr g))) := by
  rw [← arr_comp_eq]
  let e : ((D.right b).map a a'').obj (f ≫ f') ≫ ((D.left a'').map b b').obj g ≅
      ((D.left a).map b b').obj g ≫ ((D.right b').map a a'').obj (f ≫ f') :=
    eqToIso (by rw [(D.right b).map_comp]) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (((D.right b).map a a').obj f) (D.interchange f' g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (D.interchange f g) (((D.right b').map a' a'').obj f') ≪≫ α_ _ _ _ ≪≫
      eqToIso (by rw [(D.right b').map_comp])
  have he : D.interchange (f ≫ f') g = e := Iso.ext (D.interchange_comp_left f f' g)
  refine (congrArg (fun e => cell e.inv) he).trans ?_
  simp [e]

/-- The interchange with an identity is an identity. -/
@[simp]
theorem cross_id_left (a : D.hom i j) {b b' : D.hom j l} (g : b ⟶ b') :
    cross D (idArr a) (arr g) = idCell (leftArr D a (arr g)) := by
  have hd : ((D.right b).map a a).obj (𝟙 a) ≫ ((D.left a).map b b').obj g =
      ((D.left a).map b b').obj g ≫ ((D.right b').map a a).obj (𝟙 a) := by
    rw [(D.right b).map_id, (D.right b').map_id, Strict.id_comp, Strict.comp_id]
  refine (cell_eq_id_of_idempotent (D.interchange (𝟙 a) g) hd ?_).trans (congrArg idCell ?_)
  · have h := cross_comp_left D (𝟙 a) (𝟙 a) g
    simp only [arr_id, rightArr_id, lwhisker_id, rwhisker_id, hcomp_id] at h
    exact h.symm
  · rw [hd]
    simp

/-- The interchange with an identity is an identity. -/
@[simp]
theorem cross_id_right {a a' : D.hom i j} (f : a ⟶ a') (b : D.hom j l) :
    cross D (arr f) (idArr b) = idCell (rightArr D b (arr f)) := by
  have hd : ((D.right b).map a a').obj f ≫ ((D.left a').map b b).obj (𝟙 b) =
      ((D.left a).map b b).obj (𝟙 b) ≫ ((D.right b).map a a').obj f := by
    rw [(D.left a).map_id, (D.left a').map_id, Strict.id_comp, Strict.comp_id]
  refine (cell_eq_id_of_idempotent (D.interchange f (𝟙 b)) hd ?_).trans (congrArg idCell ?_)
  · have h := cross_comp_right D f (𝟙 b) (𝟙 b)
    simp only [arr_id, leftArr_id, lwhisker_id, rwhisker_id, hcomp_id] at h
    exact h.symm
  · simp

/-- The inverse of an identity 2-morphism is an identity. -/
theorem cell_inv_eq_id {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (e : f ≅ g)
    {p : Quiver.Total B} (h : cell e.hom = idCell p) : cell e.inv = idCell p :=
  cell_inv (e' := Iso.refl p.hom) h

/-- The inverse interchange with an identity is an identity. -/
@[simp]
theorem crossInv_id_left (a : D.hom i j) {b b' : D.hom j l} (g : b ⟶ b') :
    crossInv D (idArr a) (arr g) = idCell (leftArr D a (arr g)) :=
  cell_inv_eq_id (D.interchange (𝟙 a) g) (cross_id_left D a g)

/-- The inverse interchange with an identity is an identity. -/
@[simp]
theorem crossInv_id_right {a a' : D.hom i j} (f : a ⟶ a') (b : D.hom j l) :
    crossInv D (arr f) (idArr b) = idCell (rightArr D b (arr f)) :=
  cell_inv_eq_id (D.interchange f (𝟙 b)) (cross_id_right D f b)

/-! ### The actions of the endomorphisms of units -/

@[simp]
theorem arr_actLeft (x : D.hom i j) (z : D.EndUnit j) :
    arr ((D.actLeft x).obj z) = leftArr D x (arr z) :=
  arr_castEnd _ _

@[simp]
theorem arr_actRight (x : D.hom i j) (z : D.EndUnit i) :
    arr ((D.actRight x).obj z) = rightArr D x (arr z) :=
  arr_castEnd _ _

@[simp]
theorem cell_actLeft (x : D.hom i j) {z z' : D.EndUnit j} (θ : z ⟶ z') :
    cell ((D.actLeft x).map θ) = leftCell D x (cell θ) :=
  cell_castEnd _ _

@[simp]
theorem cell_actRight (x : D.hom i j) {z z' : D.EndUnit i} (θ : z ⟶ z') :
    cell ((D.actRight x).map θ) = rightCell D x (cell θ) :=
  cell_castEnd _ _

/-- A moved square is the square. -/
theorem cell_castSquare {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a') (hb : b = b')
    {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b} (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    cell (castSquare ha hb e hf).hom = cell e.hom := by
  subst ha hb; cases hf; rfl

@[simp]
theorem cell_swapLeft_hom {x y : D.hom i j} (z : D.EndUnit j) (f : x ⟶ y) :
    cell (D.swapLeft z f).hom = crossInv D (arr f) (arr z) :=
  cell_castSquare _ _ _ _

@[simp]
theorem cell_swapRight_hom {x y : D.hom i j} (z : D.EndUnit i) (f : x ⟶ y) :
    cell (D.swapRight z f).hom = cross D (arr z) (arr f) :=
  cell_castSquare _ _ _ _

@[simp]
theorem cell_swapLeft_inv {x y : D.hom i j} (z : D.EndUnit j) (f : x ⟶ y) :
    cell (D.swapLeft z f).inv = cross D (arr f) (arr z) :=
  cell_inv (e' := (D.interchange f z).symm) (cell_swapLeft_hom D z f)

@[simp]
theorem cell_swapRight_inv {x y : D.hom i j} (z : D.EndUnit i) (f : x ⟶ y) :
    cell (D.swapRight z f).inv = crossInv D (arr z) (arr f) :=
  cell_inv (e' := D.interchange z f) (cell_swapRight_hom D z f)

/-- Tensoring a composite on the left. -/
theorem leftCell_vcomp (x : D.hom i j) {A E : Cell (D.hom j l)} (h : arr A.cod = arr E.dom) :
    leftCell D x (vcomp A E) = vcomp (leftCell D x A) (leftCell D x E) := by
  obtain ⟨a, b, p, q, α⟩ := A
  obtain ⟨a', b', q', r, β⟩ := E
  cases h
  rw [← cell_comp_eq, ← mapCell_left, ← cell_map, Functor.map_comp]
  simp

/-- Tensoring a left whiskering on the left. -/
theorem leftCell_lwhisker (x : D.hom i j) {p : Quiver.Total (D.hom j l)} {A : Cell (D.hom j l)}
    (h : p.right = A.src) :
    leftCell D x (lwhisker p A) = lwhisker (leftArr D x p) (leftCell D x A) := by
  obtain ⟨a, b, f⟩ := p
  obtain ⟨b', c, g, g', θ⟩ := A
  cases h
  rw [← cell_whiskerLeft_eq, ← mapCell_left, ← cell_map, LinearTwoFun.map_whiskerLeft]
  simp

/-- Tensoring a right whiskering on the left. -/
theorem leftCell_rwhisker (x : D.hom i j) {p : Quiver.Total (D.hom j l)} {A : Cell (D.hom j l)}
    (h : A.tgt = p.left) :
    leftCell D x (rwhisker A p) = rwhisker (leftCell D x A) (leftArr D x p) := by
  obtain ⟨b', c, f⟩ := p
  obtain ⟨a, b, g, g', θ⟩ := A
  cases h
  rw [← cell_whiskerRight_eq, ← mapCell_left, ← cell_map, LinearTwoFun.map_whiskerRight]
  simp

/-- Tensoring a left whiskering on the right. -/
theorem rightCell_lwhisker (y : D.hom j l) {p : Quiver.Total (D.hom i j)} {A : Cell (D.hom i j)}
    (h : p.right = A.src) :
    rightCell D y (lwhisker p A) = lwhisker (rightArr D y p) (rightCell D y A) := by
  obtain ⟨a, b, f⟩ := p
  obtain ⟨b', c, g, g', θ⟩ := A
  cases h
  rw [← cell_whiskerLeft_eq, ← mapCell_right, ← cell_map, LinearTwoFun.map_whiskerLeft]
  simp

/-- Tensoring a right whiskering on the right. -/
theorem rightCell_rwhisker (y : D.hom j l) {p : Quiver.Total (D.hom i j)} {A : Cell (D.hom i j)}
    (h : A.tgt = p.left) :
    rightCell D y (rwhisker A p) = rwhisker (rightCell D y A) (rightArr D y p) := by
  obtain ⟨b', c, f⟩ := p
  obtain ⟨a, b, g, g', θ⟩ := A
  cases h
  rw [← cell_whiskerRight_eq, ← mapCell_right, ← cell_map, LinearTwoFun.map_whiskerRight]
  simp

/-- The left action on a left whiskering. -/
theorem actLeft_map_whiskerLeft (x : D.hom i j) (z : D.EndUnit j) {z' z'' : D.EndUnit j}
    (θ : z' ⟶ z'') : (D.actLeft x).map (z ◁ θ) = eqToHom (D.actLeft_comp x z z') ≫
      (D.actLeft x).obj z ◁ (D.actLeft x).map θ ≫ eqToHom (D.actLeft_comp x z z'').symm := by
  apply eq_of_cell
  simp [leftCell_lwhisker]

/-- The left action on a right whiskering. -/
theorem actLeft_map_whiskerRight (x : D.hom i j) {z z' : D.EndUnit j} (θ : z ⟶ z')
    (z'' : D.EndUnit j) : (D.actLeft x).map (θ ▷ z'') = eqToHom (D.actLeft_comp x z z'') ≫
      (D.actLeft x).map θ ▷ (D.actLeft x).obj z'' ≫ eqToHom (D.actLeft_comp x z' z'').symm := by
  apply eq_of_cell
  simp [leftCell_rwhisker]

/-- The right action on a left whiskering. -/
theorem actRight_map_whiskerLeft (x : D.hom i j) (z : D.EndUnit i) {z' z'' : D.EndUnit i}
    (θ : z' ⟶ z'') : (D.actRight x).map (z ◁ θ) = eqToHom (D.actRight_comp x z z') ≫
      (D.actRight x).obj z ◁ (D.actRight x).map θ ≫ eqToHom (D.actRight_comp x z z'').symm := by
  apply eq_of_cell
  simp [rightCell_lwhisker]

/-- The right action on a right whiskering. -/
theorem actRight_map_whiskerRight (x : D.hom i j) {z z' : D.EndUnit i} (θ : z ⟶ z')
    (z'' : D.EndUnit i) : (D.actRight x).map (θ ▷ z'') = eqToHom (D.actRight_comp x z z'') ≫
      (D.actRight x).map θ ▷ (D.actRight x).obj z'' ≫ eqToHom (D.actRight_comp x z' z'').symm := by
  apply eq_of_cell
  simp [rightCell_rwhisker]

end FurtherProofs.MultifusionClassification
