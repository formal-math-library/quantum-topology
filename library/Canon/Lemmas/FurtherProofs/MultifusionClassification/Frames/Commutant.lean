/-
The linear Gray category of strict 2-functors that commute with an action.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Composites
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors

/-!
# The linear Gray category of an action

Strict 2-functors that commute with an action are composed, and their transformations interchange up
to the naturality of the first one.  So they form a linear Gray category.

## Main definitions

* `ActedFamily.FunctorClass M`: classes of strict 2-functors that are closed under composition.
* `ActedFamily.FunctorClass.gray P`: the linear Gray category of a class.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open GrayCategories (mkTwoFun)

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j l m : ι}

variable (M) in
/-- A class of strict 2-functors that commute with the action, closed under composition and with
finite-dimensional spaces of modifications. -/
structure FunctorClass where
  /-- The members of the class. -/
  mem {i j : ι} : M.Fun i j → Prop
  /-- Identities are members. -/
  one (i : ι) : mem (Fun.id M i)
  /-- Composites of members are members. -/
  mul {i j l : ι} {U : M.Fun i j} {V : M.Fun j l} : mem U → mem V → mem (U.comp V)
  /-- The spaces of modifications between members are finite-dimensional. -/
  finite {i j : ι} {U V : M.Fun i j} : mem U → mem V → ∀ F G : Trans U V,
    Module.Finite k (modifications F G)

/-- Functors to transformations are equal if they have the same objects and components. -/
theorem functor_ext {A : Type*} [Category A] {U V : M.Fun i j} {P Q : A ⥤ Trans U V}
    (h : ∀ a, P.obj a = Q.obj a) (h' : ∀ {a b : A} (f : a ⟶ b) (x : M.hom j),
      cell (component (P.map f) x) = cell (component (Q.map f) x)) : P = Q :=
  CategoryTheory.Functor.ext h fun a b f =>
    (conj_eqToHom_iff_heq _ _ (h a) (h b)).2 (modification_heq (h a) (h b) (h' f))

namespace FunctorClass

variable (P : M.FunctorClass)

variable (i j) in
/-- The 2-category of the members of a class. -/
abbrev functors : LinearTwoCat.{w, u} k := (core (P.mem (i := i) (j := j)) P.finite).toTwoCat

variable {P}

/-- The composite of two members. -/
def tensorObj (U : P.functors i j) (V : P.functors j l) : P.functors i l :=
  ⟨U.1.comp V.1, P.mul U.2 V.2⟩

/-- Composition with a member after others. -/
def leftFun (U : P.functors i j) : LinearTwoFun (P.functors j l) (P.functors i l) (tensorObj U) :=
  mkTwoFun _ (fun V W =>
      { obj := fun F => Trans.under U.1 (V := V.1) (W := W.1) F
        map := fun Γ => mapUnder U.1 Γ
        map_id := fun F => Subtype.ext (funext fun x => (U.1.fn.map _ _).map_id (F.app x))
        map_comp := fun Γ Δ => Subtype.ext (funext fun x =>
          (U.1.fn.map _ _).map_comp (component Γ x) (component Δ x)) })
    (fun V W => ⟨⟨fun {_ _ Γ Δ} => Subtype.ext (funext fun x =>
        (U.1.fn.linear (V.1.obj x) (W.1.obj x)).1.map_add (f := component Γ x)
          (g := component Δ x))⟩,
      ⟨fun Γ c => Subtype.ext (funext fun x =>
        (U.1.fn.linear (V.1.obj x) (W.1.obj x)).2.map_smul (component Γ x) c)⟩⟩)
    (fun V => Trans.under_id U.1 V.1) (fun F G => Trans.under_comp U.1 F G)
    (fun F G G' Γ => modification_heq (Trans.under_comp U.1 F G) (Trans.under_comp U.1 F G')
      fun x => GrayWords.cell_map_whiskerLeft U.1.fn (F.app x) (component Γ x))
    (fun {_ _ _ F F'} Γ G => modification_heq (Trans.under_comp U.1 F G) (Trans.under_comp U.1 F' G)
      fun x => GrayWords.cell_map_whiskerRight U.1.fn (component Γ x) (G.app x))

/-- Composition with a member before others. -/
def rightFun (W : P.functors j l) :
    LinearTwoFun (P.functors i j) (P.functors i l) (fun U => tensorObj U W) :=
  mkTwoFun _ (fun U V =>
      { obj := fun F => Trans.after (U := U.1) (V := V.1) F W.1
        map := fun Γ => mapAfter Γ W.1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)
    (fun _ _ => HEq.rfl)

/-- The values at an object, as a strict 2-functor. -/
def evaluation (x : M.hom j) : LinearTwoFun (P.functors i j) (M.hom i) (fun U => U.1.obj x) :=
  mkTwoFun _ (fun _ _ =>
      { obj := fun F => Trans.app F x
        map := fun Γ => component Γ x
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => HEq.rfl)
    (fun _ _ => HEq.rfl)

/-- Modifications are equal if their values are. -/
theorem ext_evaluation {U V : P.functors i j} {F G : U ⟶ V} {Γ Δ : F ⟶ G}
    (h : ∀ x, mapFun (evaluation x) (cell Γ) = mapFun (evaluation x) (cell Δ)) : Γ = Δ :=
  Subtype.ext (funext fun x => cell_injective (h x))

variable (P) in
/-- The linear Gray category of the members of a class. -/
def gray : LinearGrayCat.{w, u} k ι where
  hom := P.functors
  unit i := ⟨Fun.id M i, P.one i⟩
  tensor := tensorObj
  tensor_assoc _ _ _ := rfl
  unit_tensor _ := rfl
  tensor_unit _ := rfl
  left := leftFun
  right := rightFun
  left_unit U V := heq_of_eq (functor_ext (fun F => Trans.id_under F) fun _ _ => rfl)
  right_unit U V := HEq.rfl
  left_tensor U V W X := heq_of_eq (functor_ext (fun F => Trans.under_under U.1 V.1 F)
    fun _ _ => rfl)
  right_tensor U V W X := HEq.rfl
  left_right U V W X := heq_of_eq (functor_ext (fun F => rfl) fun _ _ => rfl)
  interchange F G := Trans.cross F G
  interchange_natural_left Γ G := Subtype.ext (funext fun x => Γ.2.1 (Trans.app G x))
  interchange_natural_right F _ _ Δ := Subtype.ext (funext fun x => F.natural (component Δ x))
  interchange_comp_left F F' G := ext_evaluation fun x => by
    simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
      map_mul]
    exact (Trans.cell_compNat F F' (Trans.app G x)).trans (congrArg₂ (· * ·) (left_cell _ _)
      (right_cell _ _))
  interchange_comp_right F G G' := ext_evaluation fun x => by
    simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
      map_mul]
    exact (F.nat_comp (Trans.app G x) (Trans.app G' x)).trans (congrArg₂ (· * ·) (right_cell _ _)
      (left_cell _ _))
  left_interchange W _ _ _ _ F G := modification_heq
    ((Trans.under_comp _ _ _).trans (congrArg (Trans.comp _) (Trans.under_under _ _ G)))
    ((Trans.under_comp _ _ _).trans (congrArg (Trans.comp · _) (Trans.under_under _ _ G)))
    fun x => (Trans.cell_underNat _ F (Trans.app G x)).symm
  right_interchange W _ _ _ _ F G := HEq.rfl
  middle_interchange W _ _ _ _ F G := modification_heq
    (congrArg (Trans.comp _) (Trans.under_under _ _ G).symm)
    (congrArg (Trans.comp · _) (Trans.under_under _ _ G).symm) fun x => rfl

end FunctorClass

end ActedFamily

end FurtherProofs.MultifusionClassification
