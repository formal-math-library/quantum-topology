/-
Universal 2-morphisms from the values of strict functors.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Composite
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.FunctorCells
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Universal

/-!
# Universal 2-morphisms from values

A 2-morphism from a value of a strict 2-functor to a 1-morphism `b` is a counit if it is universal
among those from values, also after 1-morphisms. For a base change of linear Gray categories the
universal arrows of `t` give counits to the actions of the objects, and, since all endomorphisms of
a unit are retracts of multiples of values, there is a counit to each of them.

## Main definitions

* `FurtherProofs.MultifusionClassification.IsCounit`: counits.
* `FurtherProofs.MultifusionClassification.IsActCounit`: counits to an endomorphism of a unit,
  also after tensoring with an object.

## Main results

* `FurtherProofs.MultifusionClassification.IsBaseChange.exists_isActCounit`: every endomorphism
  of a unit of a base change is the target of a counit.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory HigherFusion Bicategory ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) {y z : B} {ρ : y ⟶ z}
  {b : f y ⟶ f z} (w : (F.map y z).obj ρ ⟶ b)

/-- The map on 2-morphisms given by a 2-morphism from a value. -/
def counitMap {x : B} {c : x ⟶ z} {g : x ⟶ y} (ξ : c ⟶ g ≫ ρ) :
    (F.map x z).obj c ⟶ (F.map x y).obj g ≫ b :=
  (F.map x z).map ξ ≫ eqToHom (F.map_comp g ρ) ≫ (F.map x y).obj g ◁ w

/-- A 2-morphism from a value of a strict 2-functor is a *counit* if it is universal among those
from values, also after 1-morphisms. -/
def IsCounit : Prop :=
  ∀ ⦃x : B⦄ (c : x ⟶ z) (g : x ⟶ y), Function.Bijective (counitMap F w (c := c) (g := g))

variable {F w}

/-- 2-morphisms from a value factor uniquely through a counit. -/
theorem IsCounit.bijective (hw : IsCounit F w) (c : y ⟶ z) :
    Function.Bijective fun ξ : c ⟶ ρ => (F.map y z).map ξ ≫ w := by
  let V : (F.map y y).obj (𝟙 y) ≫ b ≅ b := eqToIso (by rw [F.map_id, Strict.id_comp])
  have e (ξ : c ⟶ ρ) : counitMap F w (ξ ≫ (λ_ ρ).inv) ≫ V.hom = (F.map y z).map ξ ≫ w := by
    apply eq_of_cell
    simp [counitMap, V, Strict.leftUnitor_eqToIso, eqToHom_map]
  refine (funext e : _ = _) ▸ ?_
  exact V.homToEquiv.bijective.comp ((hw c (𝟙 y)).comp (λ_ ρ).symm.homToEquiv.bijective)

/-- Counits may be composed with values. -/
theorem IsCounit.comp (hw : IsCounit F w) {a : B} (h : a ⟶ y) :
    IsCounit F (eqToHom (F.map_comp h ρ) ≫ (F.map a y).obj h ◁ w) := by
  intro x c g
  let V : (F.map x y).obj (g ≫ h) ≫ b ≅ (F.map x a).obj g ≫ (F.map a y).obj h ≫ b :=
    eqToIso (by rw [F.map_comp, Strict.assoc])
  have e (ξ : c ⟶ g ≫ h ≫ ρ) : counitMap F w (ξ ≫ (α_ g h ρ).inv) ≫ V.hom =
      counitMap F (eqToHom (F.map_comp h ρ) ≫ (F.map a y).obj h ◁ w) ξ := by
    apply eq_of_cell
    simp [counitMap, V, Strict.associator_eqToIso, eqToHom_map, mapArr_hcomp,
      lwhisker_hcomp (A := cell w) (p := mapArr F (arr g)) (q := mapArr F (arr h)) rfl rfl]
  refine (funext e : _ = _) ▸ ?_
  exact V.homToEquiv.bijective.comp ((hw c (g ≫ h)).comp (α_ g h ρ).symm.homToEquiv.bijective)

/-- A retract of a counit is a counit. -/
theorem IsCounit.of_retract (hw : IsCounit F w) {ρ' : y ⟶ z} {b' : f y ⟶ f z}
    {w' : (F.map y z).obj ρ' ⟶ b'} (r : Retract ρ' ρ) (s : Retract b' b)
    (hi : w' ≫ s.i = (F.map y z).map r.i ≫ w) (hr : (F.map y z).map r.r ≫ w' = w ≫ s.r) :
    IsCounit F w' := by
  intro x c g
  have h₁ (ξ : c ⟶ g ≫ ρ') : counitMap F w (ξ ≫ g ◁ r.i) = counitMap F w' ξ ≫ _ ◁ s.i := by
    simp [counitMap, F.map_whiskerLeft, ← whiskerLeft_comp, hi]
  have h₂ (ξ : c ⟶ g ≫ ρ) : counitMap F w' (ξ ≫ g ◁ r.r) = counitMap F w ξ ≫ _ ◁ s.r := by
    simp [counitMap, F.map_whiskerLeft, ← whiskerLeft_comp, hr]
  refine ⟨fun ξ ξ' h => ?_, fun κ => ?_⟩
  · have h₃ := (hw c g).1 ((h₁ ξ).trans ((congrArg (· ≫ _) h).trans (h₁ ξ').symm))
    simpa [← whiskerLeft_comp] using congrArg (· ≫ g ◁ r.r) h₃
  · obtain ⟨ξ, hξ⟩ := (hw c g).2 (κ ≫ _ ◁ s.i)
    exact ⟨ξ ≫ g ◁ r.r, by simp [h₂, hξ, ← whiskerLeft_comp]⟩

/-- A 2-morphism that is isomorphic to a counit is a counit. -/
theorem IsCounit.of_iso (hw : IsCounit F w) {ρ' : y ⟶ z} {b' : f y ⟶ f z}
    {w' : (F.map y z).obj ρ' ⟶ b'} (e : ρ' ≅ ρ) (e' : b' ≅ b)
    (h : w' ≫ e'.hom = (F.map y z).map e.hom ≫ w) : IsCounit F w' :=
  hw.of_retract (Retract.ofIso e) (Retract.ofIso e') h (by
    change (F.map y z).map e.inv ≫ w' = w ≫ e'.inv
    rw [Iso.eq_comp_inv, Category.assoc, h, ← Functor.map_comp_assoc, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp])

end

section

variable {ι : Type} {C D : LinearGrayCat.{w, u} k ι} (Φ : C ⟶ D) {i j : ι} {R : C.EndUnit j}
  {b : D.EndUnit j} (u : (LinearGrayCat.Functor.endMap Φ j).obj R ⟶ b)

/-- A 2-morphism from a value, tensored on the left with the value of an object. -/
def actCounit (x : C.hom i j) : ((Φ.fn i j).map x x).obj ((C.actLeft x).obj R) ⟶
    (D.actLeft (Φ.obj i j x)).obj b :=
  eqToHom (Functor.congr_obj (Φ.actLeft_comp_fn x) R) ≫ (D.actLeft (Φ.obj i j x)).map u

/-- A 2-morphism from a value of an endomorphism of a unit is a *central counit* if it is a counit
after tensoring with the value of any object. -/
def IsActCounit : Prop :=
  ∀ ⦃i : ι⦄ (x : C.hom i j), IsCounit (Φ.fn i j) (actCounit Φ u x)

variable {Φ u}

/-- A retract of a central counit is one. -/
theorem IsActCounit.of_retract (hu : IsActCounit Φ u) {R' : C.EndUnit j} {b' : D.EndUnit j}
    {u' : (LinearGrayCat.Functor.endMap Φ j).obj R' ⟶ b'} (r : Retract R' R) (s : Retract b' b)
    (hi : u' ≫ s.i = (LinearGrayCat.Functor.endMap Φ j).map r.i ≫ u)
    (hr : (LinearGrayCat.Functor.endMap Φ j).map r.r ≫ u' = u ≫ s.r) :
    IsActCounit Φ u' := by
  intro i x
  refine (hu x).of_retract (r.map (C.actLeft x)) (s.map (D.actLeft (Φ.obj i j x))) ?_ ?_
  · apply eq_of_cell
    have h := congrArg (fun t => cell ((D.actLeft (Φ.obj i j x)).map t)) hi
    simp at h
    simp [actCounit, h]
  · apply eq_of_cell
    have h := congrArg (fun t => cell ((D.actLeft (Φ.obj i j x)).map t)) hr
    simp at h
    simp [actCounit, h]

/-- Central counits may be composed with values. -/
theorem IsActCounit.comp (hu : IsActCounit Φ u) (h : C.EndUnit j) :
    IsActCounit Φ (eqToHom (LinearGrayCat.Functor.endMap_comp Φ j h R) ≫
      (LinearGrayCat.Functor.endMap Φ j).obj h ◁ u) := by
  intro i x
  refine ((hu x).comp ((C.actLeft x).obj h)).of_iso (eqToIso (C.actLeft_comp x h R))
    (eqToIso ((D.actLeft_comp _ _ _).trans
      (congrArg (· ≫ _) (Functor.congr_obj (Φ.actLeft_comp_fn x) h).symm))) ?_
  apply eq_of_cell
  simp [actCounit, eqToHom_map, leftCell_lwhisker D (Φ.obj i j x) (A := cell u)
    (p := mapArr (Φ.fn j j) (arr h)) (Φ.obj_unit j)]

/-- 2-morphisms from a value factor uniquely through a central counit. -/
theorem IsActCounit.bijective (hu : IsActCounit Φ u) (c : C.EndUnit j) :
    Function.Bijective fun ξ : c ⟶ R => (LinearGrayCat.Functor.endMap Φ j).map ξ ≫ u := by
  have h := hu (C.unit j) c (𝟙 (C.unit j))
  have hR : arr R = arr (𝟙 (C.unit j) ≫ (C.actLeft (C.unit j)).obj R) := by simp
  have key (ξ : c ⟶ 𝟙 (C.unit j) ≫ (C.actLeft (C.unit j)).obj R) :
      cell (counitMap (Φ.fn j j) (actCounit Φ u (C.unit j)) ξ) =
        vcomp (mapCell (Φ.fn j j) (cell ξ)) (cell u) := by
    simp [counitMap, actCounit, Φ.obj_unit]
  refine ⟨fun ξ ξ' e => ?_, fun κ => ?_⟩
  · have h₁ := h.1 (a₁ := castCell ξ rfl hR) (a₂ := castCell ξ' rfl hR) (eq_of_cell (by
      simpa [key] using congrArg cell e))
    exact eq_of_cell (by simpa only [cell_castCell] using congrArg cell h₁)
  · obtain ⟨ξ, hξ⟩ := h.2 (castCell κ (by simp) (by
      rw [(Φ.fn j j).map_id, Strict.id_comp]
      simp [Φ.obj_unit]))
    refine ⟨castCell ξ rfl hR.symm, eq_of_cell ?_⟩
    simpa using (key ξ).symm.trans ((congrArg cell hξ).trans (cell_castCell κ _ _))

/-- A retract of the target of a central counit is the target of one. -/
theorem IsActCounit.exists_of_retract (hu : IsActCounit Φ u) [IsIdempotentComplete (C.EndUnit j)]
    {b' : D.EndUnit j} (s : Retract b' b) :
    ∃ (R' : C.EndUnit j) (u' : (LinearGrayCat.Functor.endMap Φ j).obj R' ⟶ b'),
      IsActCounit Φ u' := by
  obtain ⟨p, hp⟩ := (hu.bijective R).2 (u ≫ s.r ≫ s.i)
  have hp : (LinearGrayCat.Functor.endMap Φ j).map p ≫ u = u ≫ s.r ≫ s.i := hp
  have hpp : p ≫ p = p := (hu.bijective R).1 (by simp [hp, reassoc_of% hp])
  obtain ⟨R', i, q, hi, hq⟩ := IsIdempotentComplete.idempotents_split R p hpp
  refine ⟨R', (LinearGrayCat.Functor.endMap Φ j).map i ≫ u ≫ s.r,
    hu.of_retract ⟨i, q, hi⟩ s ?_ ?_⟩
  · have hip : i ≫ p = i := by rw [← hq, reassoc_of% hi]
    rw [Category.assoc, Category.assoc, ← hp, ← Functor.map_comp_assoc, hip]
  · rw [← Functor.map_comp_assoc, hq, reassoc_of% hp, s.retract, Category.comp_id]

end

open MonoidalCategory

variable {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E'] [Preadditive E']
  [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t : E ⥤ E'} [t.Braided] [t.Additive]
  [t.Linear k] {X : CentralCat.{w, u} k ι E} {Y : CentralCat.{w, u} k ι E'}
  (Φ : X ⟶ restricted t Y)

/-- A functor over `t` carries the endomorphism of the unit of an object to that of its value. -/
def valueIso (j : ι) (a : E) : (LinearGrayCat.Functor.endMap Φ.functor j).obj
    ((X.central.fn j).obj a) ≅ (Y.central.fn j).obj (t.obj a) :=
  (Φ.compat.iso j).app a

/-- The isomorphisms respect the half-braidings. -/
theorem valueIso_halfBraiding (a : E) {i j : ι} (x : X.toGrayCat.hom i j) :
    ((Φ.functor.fn i j).map x x).map (X.central.halfBraiding a x).hom ≫
        eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actLeft_comp_fn Φ.functor x) _) ≫
        (Y.toGrayCat.actLeft (Φ.functor.obj i j x)).map (valueIso Φ j a).hom =
      eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn Φ.functor x) _) ≫
        (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map (valueIso Φ i a).hom ≫
        (Y.central.halfBraiding (t.obj a) (Φ.functor.obj i j x)).hom :=
  Φ.compat.halfBraiding a x

/-- The 2-morphism from the value of `a` to `s` of a morphism from the image of `a` to `s`. -/
def centralCounit (j : ι) {a : E} {s : E'} (ε : t.obj a ⟶ s) :
    (LinearGrayCat.Functor.endMap Φ.functor j).obj ((X.central.fn j).obj a) ⟶
      (Y.central.fn j).obj s :=
  (valueIso Φ j a).hom ≫ (Y.central.fn j).map ε

/-- The 2-morphisms with coefficients are given by the central counits. -/
theorem centralActIso_comp_map {i j : ι} (x : X.toGrayCat.hom i j) {a : E} {s : E'}
    (ε : t.obj a ⟶ s) :
    (centralActIso Φ x).hom.app a ≫ (centralAct Y (Φ.functor.obj i j x)).map ε =
      eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn Φ.functor x) _) ≫
        (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map (centralCounit Φ i ε) :=
  (congrArg (· ≫ _) (centralActIso_hom_app Φ x a)).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Y.toGrayCat.actRight (Φ.functor.obj i j x)).map_comp _ _).symm))

/-- They respect the half-braidings. -/
theorem map_halfBraiding_comp_actCounit {i j : ι} (x : X.toGrayCat.hom i j) {a : E} {s : E'}
    (ε : t.obj a ⟶ s) :
    ((Φ.functor.fn i j).map x x).map (X.central.halfBraiding a x).hom ≫
        actCounit Φ.functor (centralCounit Φ j ε) x =
      (eqToHom (Functor.congr_obj (LinearGrayCat.Functor.actRight_comp_fn Φ.functor x) _) ≫
        (Y.toGrayCat.actRight (Φ.functor.obj i j x)).map (centralCounit Φ i ε)) ≫
          (Y.central.halfBraiding s (Φ.functor.obj i j x)).hom := by
  have h := valueIso_halfBraiding Φ a x =≫
    (Y.toGrayCat.actLeft (Φ.functor.obj i j x)).map ((Y.central.fn j).map ε)
  simp only [Category.assoc, ← Y.central.natural_hom] at h
  simpa only [actCounit, centralCounit, Functor.map_comp, Category.assoc] using h

variable {Φ} (hΦ : IsBaseChange Φ)

include hΦ

/-- The universal arrows give central counits. -/
theorem IsBaseChange.isActCounit {a : E} {s : E'} {ε : t.obj a ⟶ s} (hε : IsUniversalArrow t ε)
    (j : ι) : IsActCounit Φ.functor (centralCounit Φ j ε) := by
  intro i x
  have h : IsCounit (Φ.functor.fn i j) ((centralActIso Φ x).hom.app a ≫
      (centralAct Y (Φ.functor.obj i j x)).map ε) := fun _ c g => hΦ.bijective c g ε hε
  rw [centralActIso_comp_map] at h
  refine h.of_iso (X.central.halfBraiding a x).symm
    (Y.central.halfBraiding s (Φ.functor.obj i j x)).symm ?_
  change _ ≫ (Y.central.halfBraiding s (Φ.functor.obj i j x)).inv =
    ((Φ.functor.fn i j).map x x).map (X.central.halfBraiding a x).inv ≫ _
  rw [Iso.comp_inv_eq, Category.assoc, ← map_halfBraiding_comp_actCounit,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Every endomorphism of a unit of a base change is a retract of a multiple of a value. -/
theorem IsBaseChange.exists_retract_endUnit {j : ι} (b : Y.toGrayCat.EndUnit j) :
    ∃ (f : X.toGrayCat.EndUnit j) (s : E'), Nonempty (Retract b
      ((LinearGrayCat.Functor.endMap Φ.functor j).obj f ≫ (Y.central.fn j).obj s)) := by
  have h := LinearGrayCat.Functor.obj_unit Φ.functor j
  obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract (x := X.toGrayCat.unit j) (y := X.toGrayCat.unit j)
    (castArr b h.symm h.symm)
  have e₁ : (LinearTwoCat.castEnd h).obj (castArr b h.symm h.symm) = b := eq_of_arr (by simp)
  have e₂ : (LinearTwoCat.castEnd h).obj (((Φ.functor.fn j j).map _ _).obj f ≫
      (centralAct Y (Φ.functor.obj j j (X.toGrayCat.unit j))).obj s) =
        (LinearGrayCat.Functor.endMap Φ.functor j).obj f ≫ (Y.central.fn j).obj s :=
    eq_of_arr (by simp [centralAct, h])
  exact ⟨f, s, ⟨e₂ ▸ e₁ ▸ r.map (LinearTwoCat.castEnd h)⟩⟩

/-- **Every endomorphism of a unit of a base change is the target of a central counit.** -/
theorem IsBaseChange.exists_isActCounit
    (hE : ∀ s : E', ∃ (a : E) (ε : t.obj a ⟶ s), IsUniversalArrow t ε) {j : ι}
    [IsIdempotentComplete (X.toGrayCat.EndUnit j)] (b : Y.toGrayCat.EndUnit j) :
    ∃ (R : X.toGrayCat.EndUnit j) (u : (LinearGrayCat.Functor.endMap Φ.functor j).obj R ⟶ b),
      IsActCounit Φ.functor u := by
  obtain ⟨f, s, ⟨r⟩⟩ := hΦ.exists_retract_endUnit b
  obtain ⟨a, ε, hε⟩ := hE s
  exact ((hΦ.isActCounit hε j).comp f).exists_of_retract r

end FurtherProofs.MultifusionClassification
