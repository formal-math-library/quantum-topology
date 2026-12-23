/-
1-morphisms and 2-morphisms between splittings of separable monads.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Modules

/-!
# Bimodules that are free on both sides

A 1-morphism from the splitting of `(x, A)` to that of `(y, B)` is a bimodule that is free on both
sides: it comes with generators `f : x ⟶ y` as a right module, `g : x ⟶ y` as a left module, and an
isomorphism `A ≫ g ≅ f ≫ B` for which the two actions commute.  Every bimodule over separable monads
is a summand of one of these.  Relative tensor products are given by the generators, so composition
is strictly associative and unital.

* `FurtherProofs.GrayCategories.Splitting.Hom P Q`: the 1-morphisms.  2-morphisms are maps of
  bimodules.
* `FurtherProofs.GrayCategories.Splitting.Hom.comp`: composition.
* `FurtherProofs.GrayCategories.Splitting.Hom.whiskerLeft`,
  `FurtherProofs.GrayCategories.Splitting.Hom.whiskerRight`: composition of 2-morphisms with
  1-morphisms.
* `FurtherProofs.GrayCategories.Splitting.Hom.plain`: 2-morphisms given by the generators.
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.GrayCategories.Splitting

variable {B : Type u} [Bicategory.{w, v} B] [Strict B] {P Q R S : Splitting B}

/-- A 1-morphism between splittings: a bimodule that is free on both sides. -/
structure Hom (P Q : Splitting B) where
  /-- The generators as a right module. -/
  head : P.obj ⟶ Q.obj
  /-- The generators as a left module. -/
  tail : P.obj ⟶ Q.obj
  /-- The right module. -/
  car : P.obj ⟶ Q.obj
  /-- It is free. -/
  car_eq : car = head ≫ Q.fn
  /-- The left module. -/
  lft : P.obj ⟶ Q.obj
  /-- It is free. -/
  lft_eq : lft = P.fn ≫ tail
  /-- They are isomorphic. -/
  iso : lft ≅ car
  /-- The two actions commute. -/
  comm : P.IsLeftLinear (tail ≫ Q.fn) tail (Q.rightAction car_eq iso)

namespace Hom

/-- A map of free right modules over the source of a 1-morphism, carried to its target. -/
def push (G : Hom Q R) {a : B} {p q p' q' : a ⟶ Q.obj} (hp : p' = p ≫ Q.fn) (hq : q' = q ≫ Q.fn)
    (t : p' ⟶ q') : p ≫ G.car ⟶ q ≫ G.car :=
  p ◁ G.iso.inv ≫ eqToHom (by rw [hp, G.lft_eq, Strict.assoc]) ≫ t ▷ G.tail ≫
    eqToHom (by rw [hq, G.lft_eq, Strict.assoc]) ≫ q ◁ G.iso.hom

/-- The cell of a map that is carried to the target. -/
theorem cell_push (G : Hom Q R) {a : B} {p q p' q' : a ⟶ Q.obj} (hp : p' = p ≫ Q.fn)
    (hq : q' = q ≫ Q.fn) (t : p' ⟶ q') : cell (G.push hp hq t) =
      (arr p * cell G.iso.inv) ++ ((cell t * arr G.tail) ++ (arr q * cell G.iso.hom)) := by
  rw [push, cell_comp_casts, cell_whiskerLeft, cell_whiskerRight, cell_whiskerLeft]

/-- A map of generators that is carried to the target of a 1-morphism. -/
theorem cell_push_of (G : Hom Q R) {a : B} {p q p' q' : a ⟶ Q.obj} (hp : p' = p ≫ Q.fn)
    (hq : q' = q ≫ Q.fn) (f : p ⟶ q) {t : p' ⟶ q'} (h : cell t = cell f * arr Q.fn) :
    cell (G.push hp hq t) = cell f * arr G.car := by
  have h₁ := horiz_vert (𝟙 p) f G.iso.inv (𝟙 _)
  have h₂ := horiz_vert f (𝟙 q) G.iso.inv G.iso.hom
  rw [cell_id, cell_id, arr_vert, vert_arr] at h₁
  rw [cell_id, vert_arr, ← cell_comp, G.iso.inv_hom_id] at h₂
  rw [cell_push, h, horiz_assoc, ← arr_comp, ← G.lft_eq, ← vert_assoc, h₁, h₂]

/-- An identity that is carried to the target. -/
theorem push_id (G : Hom Q R) {a : B} {p p' : a ⟶ Q.obj} (hp : p' = p ≫ Q.fn) :
    G.push hp hp (𝟙 p') = 𝟙 (p ≫ G.car) := by
  simp [push]

/-- A composite that is carried to the target. -/
theorem push_comp (G : Hom Q R) {a : B} {p q r p' q' r' : a ⟶ Q.obj} (hp : p' = p ≫ Q.fn)
    (hq : q' = q ≫ Q.fn) (hr : r' = r ≫ Q.fn) (t : p' ⟶ q') (t' : q' ⟶ r') :
    G.push hp hr (t ≫ t') = G.push hp hq t ≫ G.push hq hr t' := by
  simp [push]

/-- A map of right modules stays one when it is carried to the target of a 1-morphism. -/
theorem isRightLinear_push (G : Hom Q R) {a : B} {p q p' q' : a ⟶ Q.obj} (hp : p' = p ≫ Q.fn)
    (hq : q' = q ≫ Q.fn) {t : p' ⟶ q'} (ht : Q.IsRightLinear p q t) :
    R.IsRightLinear (p ≫ G.head) (q ≫ G.head) (G.push hp hq t) := by
  have h := exchange ht G.comm hp hq (by rw [G.lft_eq, Strict.assoc]) G.lft_eq
  have h₁ : (arr q * cell (R.rightAction G.car_eq G.iso)) ++ (arr q * cell G.iso.hom) =
      ((arr q * cell G.iso.hom) * arr R.fn) ++ (arr (q ≫ G.head) * cell R.mul) := by
    rw [← arr_horiz_vert_of q _ rfl, rightAction_hom, ← cell_whiskerRight, ← cell_whiskerLeft,
      arr_horiz_vert_of q _ (by rw [G.car_eq, R.sq_eq, Strict.assoc]), cell_whiskerRight,
      cell_whiskerLeft, ← horiz_assoc, ← horiz_assoc, arr_comp]
  have h₂ : ((arr p * cell G.iso.inv) * arr R.fn) ++
      (arr p * cell (R.rightAction G.car_eq G.iso)) =
        (arr (p ≫ G.head) * cell R.mul) ++ (arr p * cell G.iso.inv) := by
    rw [horiz_assoc, ← cell_whiskerRight, ← arr_horiz_vert_of p _ rfl, cell_whiskerRight,
      inv_rightAction, ← cell_whiskerLeft, arr_horiz_vert_of p _ G.car_eq.symm, cell_whiskerLeft,
      ← horiz_assoc, arr_comp]
  have h₃ : cell (G.push hp hq t) * arr R.fn = ((arr p * cell G.iso.inv) * arr R.fn) ++
      ((cell t * arr (G.tail ≫ R.fn)) ++ ((arr q * cell G.iso.hom) * arr R.fn)) := by
    rw [cell_push, ← cell_whiskerLeft, ← cell_whiskerLeft, ← cell_whiskerRight,
      vert_horiz_arr_triple _ (by rw [hp, G.lft_eq, Strict.assoc]) _
        (by rw [hq, G.lft_eq, Strict.assoc]), cell_whiskerRight t, horiz_assoc, arr_comp]
  rw [IsRightLinear, h₃, vert_assoc, vert_assoc, ← h₁, ← vert_assoc (cell t * _), ← h,
    ← vert_assoc, ← vert_assoc, h₂, cell_push]
  simp only [vert_assoc]

/-- A map of bimodules. -/
def IsMap (F F' : Hom P Q) (θ : F.car ⟶ F'.car) : Prop :=
  Q.IsRightLinear F.head F'.head θ ∧
    P.IsLeftLinear F.tail F'.tail (F.iso.hom ≫ θ ≫ F'.iso.inv)

instance : Category.{w} (Hom P Q) where
  Hom F F' := {θ : F.car ⟶ F'.car // IsMap F F' θ}
  id F := ⟨𝟙 F.car, isRightLinear_id F.car_eq, by
    rw [Category.id_comp, F.iso.hom_inv_id]
    exact isLeftLinear_id F.lft_eq⟩
  comp {F F' F''} θ θ' := ⟨θ.1 ≫ θ'.1, θ.2.1.comp θ'.2.1, by
    have h := θ.2.2.comp θ'.2.2
    simpa only [Category.assoc, F'.iso.inv_hom_id_assoc] using h⟩
  id_comp θ := Subtype.ext (Category.id_comp θ.1)
  comp_id θ := Subtype.ext (Category.comp_id θ.1)
  assoc θ κ ρ := Subtype.ext (Category.assoc _ _ _)

/-- The left action on the right module of a 1-morphism. -/
def act (F : Hom P Q) : P.fn ≫ F.car ⟶ F.car := P.leftAction F.lft_eq F.iso

/-- The left action is a map of right modules. -/
theorem isRightLinear_act (F : Hom P Q) : Q.IsRightLinear (P.fn ≫ F.head) F.head F.act := by
  have h₁ := leftAction_inv F.lft_eq F.iso
  have h₂ := inv_rightAction F.car_eq F.iso
  have key : ((cell F.act * arr Q.fn) ++ (arr F.head * cell Q.mul)) ++ cell F.iso.inv =
      ((arr (P.fn ≫ F.head) * cell Q.mul) ++ cell F.act) ++ cell F.iso.inv := by
    have h₃ : (cell F.act * arr Q.fn) ++ (cell F.iso.inv * arr Q.fn) =
        (arr P.fn * (cell F.iso.inv * arr Q.fn)) ++ (cell P.mul * arr (F.tail ≫ Q.fn)) := by
      rw [← vert_horiz_arr_of _ rfl, act, h₁, ← cell_whiskerLeft, ← cell_whiskerRight,
        vert_horiz_arr_of _ (by rw [F.lft_eq, P.sq_eq, Strict.assoc]), cell_whiskerLeft,
        cell_whiskerRight, horiz_assoc, horiz_assoc, arr_comp]
    have h₄ : (arr P.fn * (cell F.iso.inv * arr Q.fn)) ++
        (arr P.fn * cell (Q.rightAction F.car_eq F.iso)) =
          (arr (P.fn ≫ F.head) * cell Q.mul) ++ (arr P.fn * cell F.iso.inv) := by
      rw [← cell_whiskerRight, ← arr_horiz_vert_of _ _ rfl, cell_whiskerRight, h₂,
        ← cell_whiskerLeft, arr_horiz_vert_of _ _ F.car_eq.symm, cell_whiskerLeft, ← horiz_assoc,
        arr_comp]
    rw [vert_assoc, ← h₂, ← vert_assoc, h₃, vert_assoc, ← F.comm, ← vert_assoc, h₄, vert_assoc,
      vert_assoc, act, h₁]
  have h := congrArg (· ++ cell F.iso.hom) key
  rwa [vert_assoc, vert_assoc (arr (P.fn ≫ F.head) * _ ++ _), ← cell_comp, F.iso.inv_hom_id,
    vert_assoc, vert_assoc, vert_arr, ← cell_whiskerLeft, vert_arr_of F.car_eq,
    cell_whiskerLeft] at h

/-- A map of free left modules over the target of a 1-morphism, carried to its source. -/
def pull (F : Hom P Q) {z : B} {u v u' v' : Q.obj ⟶ z} (hu : u' = Q.fn ≫ u) (hv : v' = Q.fn ≫ v)
    (s : u' ⟶ v') : F.lft ≫ u ⟶ F.lft ≫ v :=
  F.iso.hom ▷ u ≫ eqToHom (by rw [hu, F.car_eq, Strict.assoc]) ≫ F.head ◁ s ≫
    eqToHom (by rw [hv, F.car_eq, Strict.assoc]) ≫ F.iso.inv ▷ v

/-- The cell of a map that is carried to the source. -/
theorem cell_pull (F : Hom P Q) {z : B} {u v u' v' : Q.obj ⟶ z} (hu : u' = Q.fn ≫ u)
    (hv : v' = Q.fn ≫ v) (s : u' ⟶ v') : cell (F.pull hu hv s) =
      (cell F.iso.hom * arr u) ++ ((arr F.head * cell s) ++ (cell F.iso.inv * arr v)) := by
  rw [pull, cell_comp_casts, cell_whiskerRight, cell_whiskerLeft, cell_whiskerRight]

/-- A map of left modules stays one when it is carried to the source of a 1-morphism. -/
theorem isLeftLinear_pull (F : Hom P Q) {z : B} {u v u' v' : Q.obj ⟶ z} (hu : u' = Q.fn ≫ u)
    (hv : v' = Q.fn ≫ v) {s : u' ⟶ v'} (hs : Q.IsLeftLinear u v s) :
    P.IsLeftLinear (F.tail ≫ u) (F.tail ≫ v) (F.pull hu hv s) := by
  have h := exchange F.isRightLinear_act hs (by rw [F.car_eq, Strict.assoc]) F.car_eq hu hv
  have h₁ : (arr P.fn * (cell F.iso.hom * arr u)) ++ (cell F.act * arr u) =
      (cell P.mul * arr (F.tail ≫ u)) ++ (cell F.iso.hom * arr u) := by
    rw [← horiz_assoc, ← cell_whiskerLeft, ← vert_horiz_arr_of _ rfl, cell_whiskerLeft, act,
      hom_leftAction, ← cell_whiskerRight, vert_horiz_arr_of _ F.lft_eq.symm, cell_whiskerRight,
      horiz_assoc, arr_comp]
  have h₂ : (arr P.fn * (cell F.iso.inv * arr v)) ++ (cell P.mul * arr (F.tail ≫ v)) =
      (cell F.act * arr v) ++ (cell F.iso.inv * arr v) := by
    rw [arr_comp, ← horiz_assoc, ← horiz_assoc, ← cell_whiskerLeft, ← cell_whiskerRight P.mul,
      ← vert_horiz_arr_of _ (by rw [F.lft_eq, P.sq_eq, Strict.assoc]), cell_whiskerLeft,
      cell_whiskerRight, ← leftAction_inv F.lft_eq F.iso, ← vert_horiz_arr_of _ rfl]
    rfl
  have h₃ : arr P.fn * cell (F.pull hu hv s) = (arr P.fn * (cell F.iso.hom * arr u)) ++
      ((arr (P.fn ≫ F.head) * cell s) ++ (arr P.fn * (cell F.iso.inv * arr v))) := by
    rw [cell_pull, ← cell_whiskerRight, ← cell_whiskerLeft, ← cell_whiskerRight,
      arr_horiz_vert_triple _ _ (by rw [hu, F.car_eq, Strict.assoc]) _
        (by rw [hv, F.car_eq, Strict.assoc]), cell_whiskerLeft F.head, ← horiz_assoc, arr_comp]
  rw [IsLeftLinear, h₃, vert_assoc, vert_assoc, h₂, ← vert_assoc (arr (P.fn ≫ F.head) * _), h,
    ← vert_assoc, ← vert_assoc, h₁, cell_pull]
  simp only [vert_assoc]

/-- A 1-morphism is determined by its generators and the cell of its isomorphism. -/
theorem ext_cell {F F' : Hom P Q} (h₁ : F.head = F'.head) (h₂ : F.tail = F'.tail)
    (h : cell F.iso.hom = cell F'.iso.hom) : F = F' := by
  obtain ⟨f, g, c, hc, l, hl, e, he⟩ := F
  obtain ⟨f', g', c', hc', l', hl', e', he'⟩ := F'
  obtain ⟨-, -, h₃, h₄, h₅⟩ := cell_eq_iff.1 h
  dsimp only at h₁ h₂ h₃ h₄ h₅
  subst h₁ h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  obtain rfl := Iso.ext (eq_of_heq h₅)
  rfl

/-- 1-morphisms between equal splittings are equal if their generators and isomorphisms are. -/
theorem heq_of_cells {P' Q' : Splitting B} {F : Hom P Q} {F' : Hom P' Q'} (hP : P = P')
    (hQ : Q = Q') (h₁ : arr F.head = arr F'.head) (h₂ : arr F.tail = arr F'.tail)
    (h₃ : cell F.iso.hom = cell F'.iso.hom) : F ≍ F' := by
  subst hP hQ
  exact heq_of_eq (ext_cell (dom_eq h₁) (dom_eq h₂) h₃)

/-- The identity of a splitting. -/
abbrev one (P : Splitting B) : Hom P P where
  head := P.one
  tail := P.one
  car := P.fn
  car_eq := by rw [P.one_eq, Strict.id_comp]
  lft := P.fn
  lft_eq := by rw [P.one_eq, Strict.comp_id]
  iso := Iso.refl P.fn
  comm := by
    have h : cell (P.rightAction (f := P.one) (by rw [P.one_eq, Strict.id_comp])
        (Iso.refl P.fn)) = cell P.mul := by
      rw [cell_rightAction, Iso.refl_hom, Iso.refl_inv, ← arr_comp, P.one_eq, arr_id_horiz,
        vert_arr, arr_vert_of P.sq_eq.symm]
    rw [IsLeftLinear, h, P.one_eq, horiz_arr_id, Strict.id_comp, P.mul_mul]

/-- The isomorphism of a composite. -/
abbrev compIso (F : Hom P Q) (G : Hom Q R) : F.lft ≫ G.tail ≅ F.head ≫ G.car :=
  whiskerRightIso F.iso G.tail ≪≫ eqToIso (by rw [F.car_eq, G.lft_eq, Strict.assoc]) ≪≫
    whiskerLeftIso F.head G.iso

/-- The cell of the isomorphism of a composite. -/
theorem cell_compIso_hom (F : Hom P Q) (G : Hom Q R) : cell (compIso F G).hom =
    (cell F.iso.hom * arr G.tail) ++ (arr F.head * cell G.iso.hom) := by
  simp only [compIso, Iso.trans_hom, whiskerRightIso_hom, eqToIso.hom, whiskerLeftIso_hom]
  rw [cell_comp_eqToHom_comp, cell_whiskerRight, cell_whiskerLeft]

/-- The cell of the inverse isomorphism of a composite. -/
theorem cell_compIso_inv (F : Hom P Q) (G : Hom Q R) : cell (compIso F G).inv =
    (arr F.head * cell G.iso.inv) ++ (cell F.iso.inv * arr G.tail) := by
  simp only [compIso, Iso.trans_inv, whiskerRightIso_inv, eqToIso.inv, whiskerLeftIso_inv,
    Category.assoc]
  rw [cell_comp_eqToHom_comp, cell_whiskerRight, cell_whiskerLeft]

/-- The composite of two 1-morphisms. -/
abbrev comp (F : Hom P Q) (G : Hom Q R) : Hom P R where
  head := F.head ≫ G.head
  tail := F.tail ≫ G.tail
  car := F.head ≫ G.car
  car_eq := by rw [G.car_eq, Strict.assoc]
  lft := F.lft ≫ G.tail
  lft_eq := by rw [F.lft_eq, Strict.assoc]
  iso := compIso F G
  comm := by
    have h := F.isLeftLinear_pull (by rw [G.lft_eq, Strict.assoc]) G.lft_eq G.comm
    have h' : cell (R.rightAction (f := F.head ≫ G.head) (by rw [G.car_eq, Strict.assoc])
        (compIso F G)) = cell (F.pull (by rw [G.lft_eq, Strict.assoc]) G.lft_eq
          (R.rightAction G.car_eq G.iso)) := by
      rw [cell_rightAction, cell_pull, cell_rightAction, cell_compIso_hom, cell_compIso_inv,
        ← cell_whiskerRight G.iso.hom, ← cell_whiskerLeft G.head,
        arr_horiz_vert_triple _ _ (by rw [G.car_eq, R.sq_eq, Strict.assoc]) _ G.car_eq.symm,
        ← cell_whiskerRight F.iso.hom, ← cell_whiskerLeft F.head,
        vert_horiz_arr_of _ (by rw [F.car_eq, G.lft_eq, Strict.assoc])]
      simp only [cell_whiskerLeft, cell_whiskerRight, arr_comp, horiz_assoc, vert_assoc]
    rw [IsLeftLinear, ← h'] at h
    rw [IsLeftLinear, h, Strict.assoc F.tail G.tail R.fn]

section

variable {F F' F'' : Hom P Q} {G G' G'' : Hom Q R} {H H' : Hom R S}

/-- The composition of a 1-morphism and a 2-morphism. -/
def whiskerLeft (F : Hom P Q) (κ : G ⟶ G') : F.comp G ⟶ F.comp G' :=
  ⟨F.head ◁ κ.1, κ.2.1.whiskerLeft G.car_eq G'.car_eq F.head, by
    have h := F.isLeftLinear_pull G.lft_eq G'.lft_eq κ.2.2
    have h' : cell ((compIso F G).hom ≫ F.head ◁ κ.1 ≫ (compIso F G').inv) =
        cell (F.pull G.lft_eq G'.lft_eq (G.iso.hom ≫ κ.1 ≫ G'.iso.inv)) := by
      rw [cell_comp, cell_comp, cell_pull, cell_compIso_hom, cell_compIso_inv, cell_comp,
        cell_comp, arr_horiz_vert_triple _ _ rfl _ rfl, cell_whiskerLeft]
      simp only [vert_assoc]
    rw [IsLeftLinear, ← h'] at h
    exact h⟩

/-- The composition of a 2-morphism and a 1-morphism. -/
def whiskerRight (θ : F ⟶ F') (G : Hom Q R) : F.comp G ⟶ F'.comp G :=
  ⟨G.push F.car_eq F'.car_eq θ.1, G.isRightLinear_push F.car_eq F'.car_eq θ.2.1, by
    have h : (compIso F G).hom ≫ G.push F.car_eq F'.car_eq θ.1 ≫ (compIso F' G).inv =
        (F.iso.hom ≫ θ.1 ≫ F'.iso.inv) ▷ G.tail := by
      simp [push, compIso]
    rw [h]
    exact θ.2.2.whiskerRight F.lft_eq F'.lft_eq G.tail⟩

/-- 2-morphisms between equal 1-morphisms are equal if their cells are. -/
theorem heq_of_cell {F₁ F₁' : Hom P Q} {θ : F ⟶ F'} {κ : F₁ ⟶ F₁'} (hF : F = F₁) (hG : F' = F₁')
    (h : cell θ.1 = cell κ.1) : θ ≍ κ := by
  subst hF hG
  exact heq_of_eq (Subtype.ext (cell_injective h))

/-- The identity is a left unit. -/
theorem one_comp (F : Hom P Q) : (one P).comp F = F :=
  ext_cell ((congrArg (· ≫ F.head) P.one_eq).trans (Strict.id_comp F.head))
    ((congrArg (· ≫ F.tail) P.one_eq).trans (Strict.id_comp F.tail)) (by
      rw [cell_compIso_hom]
      change (arr P.fn * arr F.tail) ++ (arr P.one * cell F.iso.hom) = _
      rw [P.one_eq, arr_id_horiz, ← arr_comp, arr_vert_of F.lft_eq.symm])

/-- The identity is a right unit. -/
theorem comp_one (F : Hom P Q) : F.comp (one Q) = F :=
  ext_cell ((congrArg (F.head ≫ ·) Q.one_eq).trans (Strict.comp_id F.head))
    ((congrArg (F.tail ≫ ·) Q.one_eq).trans (Strict.comp_id F.tail)) (by
      rw [cell_compIso_hom]
      change (cell F.iso.hom * arr Q.one) ++ (arr F.head * arr Q.fn) = _
      rw [Q.one_eq, horiz_arr_id, ← arr_comp, vert_arr_of F.car_eq.symm])

/-- Composition is associative. -/
theorem comp_assoc (F : Hom P Q) (G : Hom Q R) (H : Hom R S) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext_cell (Strict.assoc _ _ _) (Strict.assoc _ _ _) (by
    rw [cell_compIso_hom, cell_compIso_hom, cell_compIso_hom, cell_compIso_hom,
      ← cell_whiskerRight F.iso.hom, ← cell_whiskerLeft F.head, ← cell_whiskerRight G.iso.hom,
      ← cell_whiskerLeft G.head, vert_horiz_arr_of _ (by rw [F.car_eq, G.lft_eq, Strict.assoc]),
      arr_horiz_vert_of _ _ (by rw [G.car_eq, H.lft_eq, Strict.assoc])]
    simp only [cell_whiskerLeft, cell_whiskerRight, arr_comp, horiz_assoc, vert_assoc])

/-- Maps of the generators that respect the isomorphisms give a 2-morphism. -/
def plain (f : F.head ⟶ F'.head) (g : F.tail ⟶ F'.tail)
    (h : cell F.iso.hom ++ (cell f * arr Q.fn) = (arr P.fn * cell g) ++ cell F'.iso.hom) :
    F ⟶ F' :=
  ⟨eqToHom F.car_eq ≫ f ▷ Q.fn ≫ eqToHom F'.car_eq.symm, by
    have h₁ := isRightLinear_whiskerRight (P := Q) f
    rw [IsRightLinear] at h₁ ⊢
    rwa [cell_eqToHom_comp, cell_comp_eqToHom], by
    have h₁ := isLeftLinear_whiskerLeft (P := P) g
    have h₂ : cell (F.iso.hom ≫ (eqToHom F.car_eq ≫ f ▷ Q.fn ≫ eqToHom F'.car_eq.symm) ≫
        F'.iso.inv) = cell (P.fn ◁ g) := by
      have e := congrArg (· ++ cell F'.iso.inv) h
      rw [cell_comp, cell_comp, cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerRight,
        ← vert_assoc, e, vert_assoc, ← cell_comp, Iso.hom_inv_id, ← cell_whiskerLeft,
        vert_arr_of F'.lft_eq]
    rw [IsLeftLinear] at h₁ ⊢
    rwa [h₂]⟩

/-- The cell of a 2-morphism that is given by maps of the generators. -/
theorem cell_plain (f : F.head ⟶ F'.head) (g : F.tail ⟶ F'.tail)
    (h : cell F.iso.hom ++ (cell f * arr Q.fn) = (arr P.fn * cell g) ++ cell F'.iso.hom) :
    cell (plain f g h).1 = cell f * arr Q.fn := by
  change cell (eqToHom F.car_eq ≫ f ▷ Q.fn ≫ eqToHom F'.car_eq.symm) = _
  rw [cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerRight]

/-- Isomorphisms of the generators that respect the isomorphisms give an isomorphism. -/
def plainIso (f : F.head ≅ F'.head) (g : F.tail ≅ F'.tail)
    (h : cell F.iso.hom ++ (cell f.hom * arr Q.fn) =
      (arr P.fn * cell g.hom) ++ cell F'.iso.hom) : F ≅ F' where
  hom := plain f.hom g.hom h
  inv := plain f.inv g.inv (by
    have e := congrArg (fun S => (arr P.fn * cell g.inv) ++ (S ++ (cell f.inv * arr Q.fn))) h.symm
    simp only [vert_assoc, ← cell_whiskerLeft, ← cell_whiskerRight] at e ⊢
    rwa [← vert_assoc (cell (_ ◁ g.inv)), ← cell_comp, ← cell_comp, hom_inv_whiskerRight,
      whiskerLeft_inv_hom, ← vert_assoc (arr _), arr_vert_of F'.lft_eq.symm,
      vert_arr_of F.car_eq.symm] at e)
  hom_inv_id := Subtype.ext (cell_injective (by
    change cell ((plain f.hom g.hom h).1 ≫ (plain f.inv g.inv _).1) = arr F.car
    rw [cell_comp, cell_plain, cell_plain, ← vert_horiz_arr_of _ rfl, ← cell_comp, f.hom_inv_id,
      ← arr_comp, F.car_eq]))
  inv_hom_id := Subtype.ext (cell_injective (by
    change cell ((plain f.inv g.inv _).1 ≫ (plain f.hom g.hom h).1) = arr F'.car
    rw [cell_comp, cell_plain, cell_plain, ← vert_horiz_arr_of _ rfl, ← cell_comp, f.inv_hom_id,
      ← arr_comp, F'.car_eq]))

/-- The cell of a composition with a 1-morphism on the right. -/
theorem whiskerRight_cell (θ : F ⟶ F') (G : Hom Q R) : cell (whiskerRight θ G).1 =
    (arr F.head * cell G.iso.inv) ++ ((cell θ.1 * arr G.tail) ++ (arr F'.head * cell G.iso.hom)) :=
  G.cell_push F.car_eq F'.car_eq θ.1

/-- The cell of a map of generators composed with a 1-morphism on the right. -/
theorem whiskerRight_cell_of {θ : F ⟶ F'} {f : F.head ⟶ F'.head}
    (h : cell θ.1 = cell f * arr Q.fn) (G : Hom Q R) :
    cell (whiskerRight θ G).1 = cell f * arr G.car :=
  G.cell_push_of F.car_eq F'.car_eq f h

/-- Two 2-morphisms side by side may be composed in either order. -/
theorem whisker_exchange (θ : F ⟶ F') (κ : G ⟶ G') :
    whiskerLeft F κ ≫ whiskerRight θ G' = whiskerRight θ G ≫ whiskerLeft F' κ := by
  have h := exchange θ.2.1 κ.2.2 F.car_eq F'.car_eq G.lft_eq G'.lft_eq
  have h₁ (f : P.obj ⟶ Q.obj) : (arr f * cell κ.1) ++ (arr f * cell G'.iso.inv) =
      (arr f * cell G.iso.inv) ++ (arr f * cell (G.iso.hom ≫ κ.1 ≫ G'.iso.inv)) := by
    rw [← arr_horiz_vert_of _ _ rfl, ← arr_horiz_vert_of _ _ rfl, ← cell_comp, ← cell_comp,
      Iso.inv_hom_id_assoc]
  have h₂ (f : P.obj ⟶ Q.obj) : (arr f * cell (G.iso.hom ≫ κ.1 ≫ G'.iso.inv)) ++
      (arr f * cell G'.iso.hom) = (arr f * cell G.iso.hom) ++ (arr f * cell κ.1) := by
    rw [← arr_horiz_vert_of _ _ rfl, ← arr_horiz_vert_of _ _ rfl, ← cell_comp, ← cell_comp,
      Category.assoc, Category.assoc, G'.iso.inv_hom_id, Category.comp_id]
  refine Subtype.ext (cell_injective ?_)
  change cell (F.head ◁ κ.1 ≫ G'.push F.car_eq F'.car_eq θ.1) =
    cell (G.push F.car_eq F'.car_eq θ.1 ≫ F'.head ◁ κ.1)
  rw [cell_comp, cell_comp, cell_push, cell_push, cell_whiskerLeft, cell_whiskerLeft, ← vert_assoc,
    h₁, vert_assoc, ← vert_assoc (arr F.head * cell (_ ≫ _)), h, vert_assoc, h₂]
  simp only [vert_assoc]

end

end Hom

end FurtherProofs.GrayCategories.Splitting
