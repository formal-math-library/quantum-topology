/-
The 2-category of strict 2-functors that commute with an action.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Actions
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# Transformations that commute with an action

The strict 2-functors that commute with an action form a linear 2-category with their
transformations and the modifications of these.

## Main definitions

* `ActedFamily.Trans.comp F G`: the composite of two transformations.
* `ActedFamily.modifications F G`: the space of modifications that commute with the action.
* `ActedFamily.core P`: the 2-category on the strict 2-functors with the property `P`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open GrayCategories (TwoCatCore)

section

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k} {a b a' b' : B} (ha : a = a')
  (hb : b = b') {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : f ≍ f') (hg : g ≍ g')

include ha hb hf hg

/-- Zero does not depend on the names of the ends. -/
theorem heq_zero : (0 : f ⟶ g) ≍ (0 : f' ⟶ g') := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- Addition does not depend on the names of the ends. -/
theorem heq_add {θ κ : f ⟶ g} {θ' κ' : f' ⟶ g'} (h : θ ≍ θ') (h' : κ ≍ κ') :
    θ + κ ≍ θ' + κ' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq h, eq_of_heq h']

/-- Multiplication by scalars does not depend on the names of the ends. -/
theorem heq_smul (c : k) {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : θ ≍ θ') : c • θ ≍ c • θ' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq h]

end

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j : ι}

namespace Trans

variable {U V W X : M.Fun i j}

/-- Transformations with the same components and the same naturality are equal. -/
@[ext]
theorem ext' {F G : Trans U V} (h : ∀ x, F.app x = G.app x)
    (h' : ∀ {x y : M.hom j} (p : x ⟶ y), cell (F.nat p).hom = cell (G.nat p).hom) : F = G := by
  obtain ⟨a, n, _, _, _, _, _, _⟩ := F
  obtain ⟨a', n', _, _, _, _, _, _⟩ := G
  obtain rfl : a = a' := funext h
  obtain rfl : @n = @n' := by
    funext x y p
    exact Iso.ext (cell_injective (h' p))
  rfl

variable (F : Trans U V) (G : Trans V W) (H : Trans W X)

/-- The naturality respects 2-morphisms, in words. -/
theorem cell_natural {x y : M.hom j} {p q : x ⟶ y} (θ : p ⟶ q) :
    left (F.app x) (cell ((V.fn.map x y).map θ)) * cell (F.nat q).hom =
      cell (F.nat p).hom * right (F.app y) (cell ((U.fn.map x y).map θ)) := by
  rw [left_cell, right_cell, ← cell_comp, ← cell_comp, F.natural]

/-- Whiskering on the left by a component commutes with the action. -/
theorem left_app_act (r : S) (x : M.hom j) :
    left (F.app (M.act r x)) = left (((M.fn r).map _ _).obj (F.app x)) :=
  left_heq (U.obj_act r x) (V.obj_act r x) (F.app_act r x)

/-- Whiskering on the right by a component commutes with the action. -/
theorem right_app_act (r : S) (x : M.hom j) :
    right (F.app (M.act r x)) = right (((M.fn r).map _ _).obj (F.app x)) :=
  right_heq (U.obj_act r x) (V.obj_act r x) (F.app_act r x)

variable (U) in
/-- The identity transformation. -/
protected def id : Trans U U where
  app x := 𝟙 (U.obj x)
  nat p := eqToIso ((Strict.id_comp _).trans (Strict.comp_id _).symm)
  natural θ := cell_injective (by
    simp only [cell_comp, eqToIso.hom, cell_eqToHom, mul_one, one_mul, cell_id_whiskerLeft,
      cell_whiskerRight_id])
  nat_id x := by rw [eqToIso.hom, cell_eqToHom]
  nat_comp p q := by
    simp only [eqToIso.hom, cell_eqToHom, map_one, mul_one]
  app_act r x := by
    rw [(M.fn r).map_id, U.obj_act]
  nat_act r x y p := by
    simp only [eqToIso.hom, cell_eqToHom, map_one]
  nat_edge φ x := by
    rw [M.swap_id, eqToIso.hom, cell_eqToHom]

/-- The naturality of an identity, in words. -/
theorem cell_id_nat {x y : M.hom j} (p : x ⟶ y) : cell ((Trans.id U).nat p).hom = 1 := by
  exact cell_eqToHom (B := M.hom i) ((Strict.id_comp _).trans (Strict.comp_id _).symm)

/-- The naturality of a composite. -/
def compNat {x y : M.hom j} (p : x ⟶ y) : (F.app x ≫ G.app x) ≫ (W.fn.map x y).obj p ≅
    (U.fn.map x y).obj p ≫ F.app y ≫ G.app y :=
  eqToIso (Strict.assoc _ _ _) ≪≫ whiskerLeftIso _ (G.nat p) ≪≫
    eqToIso (Strict.assoc _ _ _).symm ≪≫ whiskerRightIso (F.nat p) _ ≪≫ eqToIso (Strict.assoc _ _ _)

/-- The naturality of a composite, in words. -/
theorem cell_compNat {x y : M.hom j} (p : x ⟶ y) : cell (F.compNat G p).hom =
    left (F.app x) (cell (G.nat p).hom) * right (G.app y) (cell (F.nat p).hom) := by
  simp only [compNat, Iso.trans_hom, cell_comp, eqToIso.hom, cell_eqToHom, one_mul, mul_one,
    whiskerLeftIso_hom, whiskerRightIso_hom, left_cell, right_cell]

/-- The composite of two transformations. -/
def comp : Trans U W where
  app x := F.app x ≫ G.app x
  nat p := F.compNat G p
  natural {x y p q} θ := cell_injective (by
    rw [cell_comp, cell_comp, ← left_cell, ← right_cell, cell_compNat, cell_compNat,
      left_comp_apply, right_comp_apply, ← mul_assoc, ← map_mul, G.cell_natural, map_mul,
      left_right_apply, mul_assoc, ← map_mul, F.cell_natural, map_mul, mul_assoc])
  nat_id x := by
    rw [cell_compNat, F.nat_id, G.nat_id, map_one, map_one, mul_one]
  nat_comp {x y z} p q := by
    rw [cell_compNat, cell_compNat, cell_compNat, F.nat_comp, G.nat_comp]
    simp only [map_mul]
    have h := exchange (F.nat p).hom (G.nat q).hom
    simp only [left_comp_apply, right_comp_apply] at h
    rw [mul_assoc, ← mul_assoc (left _ (left _ _)), h]
    simp only [left_right_apply, mul_assoc]
  app_act r x := by
    rw [(M.fn r).map_comp]
    exact heq_comp (U.obj_act r x) (V.obj_act r x) (W.obj_act r x) (F.app_act r x) (G.app_act r x)
  nat_act r x y p := by
    rw [cell_compNat, cell_compNat, map_mul, G.nat_act, F.nat_act, left_app_act, right_app_act,
      mapFun_left, mapFun_right]
    rfl
  nat_edge φ x := by
    rw [cell_compNat, M.swap_comp, G.nat_edge, F.nat_edge, left_app_act, right_app_act]

end Trans

variable {U V W X : M.Fun i j}

/-- The modifications that commute with the action. -/
def modifications (F G : Trans U V) : Submodule k (∀ x, F.app x ⟶ G.app x) where
  carrier := {Γ | (∀ {x y : M.hom j} (p : x ⟶ y), Γ x ▷ (V.fn.map x y).obj p ≫ (G.nat p).hom =
    (F.nat p).hom ≫ (U.fn.map x y).obj p ◁ Γ y) ∧
      ∀ (r : S) (x : M.hom j), Γ (M.act r x) ≍ ((M.fn r).map _ _).map (Γ x)}
  zero_mem' := ⟨fun {x y} p => by
    have h := LocallyLinear.smul_whiskerRight (0 : k) (0 : F.app x ⟶ G.app x)
      ((V.fn.map x y).obj p)
    have h' := LocallyLinear.whiskerLeft_smul ((U.fn.map x y).obj p) (0 : k)
      (0 : F.app y ⟶ G.app y)
    rw [zero_smul, zero_smul] at h h'
    rw [Pi.zero_apply, Pi.zero_apply, h, h', Limits.zero_comp, Limits.comp_zero], fun r x => by
      have := ((M.fn r).linear (U.obj x) (V.obj x)).1
      rw [Pi.zero_apply, Pi.zero_apply, Functor.map_zero]
      exact heq_zero (U.obj_act r x) (V.obj_act r x) (F.app_act r x) (G.app_act r x)⟩
  add_mem' {Γ Δ} h h' := ⟨fun {x y} p => by
    rw [Pi.add_apply, Pi.add_apply, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add, h.1,
      h'.1],
    fun r x => by
      have := ((M.fn r).linear (U.obj x) (V.obj x)).1
      rw [Pi.add_apply, Pi.add_apply, Functor.map_add]
      exact heq_add (U.obj_act r x) (V.obj_act r x) (F.app_act r x) (G.app_act r x) (h.2 r x)
        (h'.2 r x)⟩
  smul_mem' c Γ h := ⟨fun {x y} p => by
    rw [Pi.smul_apply, Pi.smul_apply, LocallyLinear.smul_whiskerRight,
      LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h.1],
    fun r x => by
      have := ((M.fn r).linear (U.obj x) (V.obj x)).1
      have := ((M.fn r).linear (U.obj x) (V.obj x)).2
      rw [Pi.smul_apply, Pi.smul_apply, Functor.map_smul]
      exact heq_smul (U.obj_act r x) (V.obj_act r x) (F.app_act r x) (G.app_act r x) c (h.2 r x)⟩

section

variable {F G H : Trans U V}

/-- Modifications by their elements. -/
theorem mem_modifications {Γ : ∀ x, F.app x ⟶ G.app x}
    (h : ∀ {x y : M.hom j} (p : x ⟶ y), right ((V.fn.map x y).obj p) (cell (Γ x)) *
      cell (G.nat p).hom = cell (F.nat p).hom * left ((U.fn.map x y).obj p) (cell (Γ y)))
    (h' : ∀ (r : S) (x : M.hom j), cell (Γ (M.act r x)) = mapFun (M.fn r) (cell (Γ x))) :
    Γ ∈ modifications F G :=
  ⟨fun p => cell_injective (by rw [cell_comp, cell_comp, ← left_cell, ← right_cell, h]),
    fun r x => heq_of_cell (U.obj_act r x) (V.obj_act r x) (F.app_act r x) (G.app_act r x) (h' r x)⟩

variable (Γ : modifications F G) (Δ : modifications G H)

/-- The naturality of a modification, in words. -/
theorem cell_modification {x y : M.hom j} (p : x ⟶ y) :
    right ((V.fn.map x y).obj p) (cell (Γ.1 x)) * cell (G.nat p).hom =
      cell (F.nat p).hom * left ((U.fn.map x y).obj p) (cell (Γ.1 y)) := by
  rw [left_cell, right_cell, ← cell_comp, ← cell_comp, Γ.2.1]

/-- A modification commutes with the action, in words. -/
theorem cell_modification_act (r : S) (x : M.hom j) :
    cell (Γ.1 (M.act r x)) = mapFun (M.fn r) (cell (Γ.1 x)) :=
  cell_heq (U.obj_act r x) (V.obj_act r x) (F.app_act r x) (G.app_act r x) (Γ.2.2 r x)

end

instance : Category.{u} (Trans U V) where
  Hom F G := modifications F G
  id F := ⟨fun x => 𝟙 (F.app x), mem_modifications
    (fun p => by rw [cell_id, cell_id, map_one, map_one, one_mul, mul_one])
    fun r x => by rw [cell_id, cell_id, map_one]⟩
  comp {F G H} Γ Δ := ⟨fun x => Γ.1 x ≫ Δ.1 x, mem_modifications
    (fun p => by
      rw [cell_comp, cell_comp, map_mul, map_mul, mul_assoc, cell_modification, ← mul_assoc,
        cell_modification, mul_assoc])
    fun r x => by
      rw [cell_comp, cell_comp, map_mul, cell_modification_act, cell_modification_act]⟩
  id_comp Γ := Subtype.ext (funext fun x => Category.id_comp _)
  comp_id Γ := Subtype.ext (funext fun x => Category.comp_id _)
  assoc Γ Δ Θ := Subtype.ext (funext fun x => Category.assoc _ _ _)

instance : Preadditive (Trans U V) where
  homGroup F G := inferInstanceAs (AddCommGroup (modifications F G))
  add_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (funext fun _ => Preadditive.comp_add _ _ _ _ _ _)

instance : Linear k (Trans U V) where
  homModule F G := inferInstanceAs (Module k (modifications F G))
  smul_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (funext fun _ => Linear.comp_smul _ _ _ _ _ _)

/-- The component of a modification. -/
abbrev component {F G : Trans U V} (Γ : F ⟶ G) (x : M.hom j) : F.app x ⟶ G.app x := Γ.1 x

/-- Whiskering on the left. -/
def whiskerLeft (F : Trans U V) {G G' : Trans V W} (Γ : G ⟶ G') : F.comp G ⟶ F.comp G' :=
  have e (x : M.hom j) : cell (f := (F.comp G).app x) (g := (F.comp G').app x)
      (F.app x ◁ component Γ x) = left (F.app x) (cell (component Γ x)) := (left_cell _ _).symm
  ⟨fun x => F.app x ◁ component Γ x, mem_modifications
    (fun {x y} p => by
      have h := exchange (F.nat p).hom (component Γ y)
      rw [left_comp_apply, left_comp_apply] at h
      refine (congrArg (_ * ·) (F.cell_compNat G' p)).trans ((?_ : _ = _).trans
        (congrArg (· * _) (F.cell_compNat G p)).symm)
      rw [e, e, ← mul_assoc, ← left_right_apply, ← map_mul, cell_modification, map_mul, mul_assoc,
        h, mul_assoc])
    fun r x => by
      rw [e, e, F.left_app_act]
      exact (congrArg (left _) (cell_modification_act Γ r x)).trans (mapFun_left _ _ _).symm⟩

/-- Whiskering on the right. -/
def whiskerRight {F F' : Trans U V} (Γ : F ⟶ F') (G : Trans V W) : F.comp G ⟶ F'.comp G :=
  have e (x : M.hom j) : cell (f := (F.comp G).app x) (g := (F'.comp G).app x)
      (component Γ x ▷ G.app x) = right (G.app x) (cell (component Γ x)) := (right_cell _ _).symm
  ⟨fun x => component Γ x ▷ G.app x, mem_modifications
    (fun {x y} p => by
      have h := exchange (component Γ x) (G.nat p).hom
      rw [right_comp_apply, right_comp_apply] at h
      refine (congrArg (_ * ·) (F'.cell_compNat G p)).trans ((?_ : _ = _).trans
        (congrArg (· * _) (F.cell_compNat G p)).symm)
      rw [e, e, ← mul_assoc, ← h, mul_assoc, ← map_mul, cell_modification, map_mul,
        left_right_apply, mul_assoc])
    fun r x => by
      rw [e, e, G.right_app_act]
      exact (congrArg (right _) (cell_modification_act Γ r x)).trans (mapFun_right _ _ _).symm⟩

/-- Modifications with equal ends are equal if their components are. -/
theorem modification_heq {F G F' G' : Trans U V} (hF : F = F') (hG : G = G') {Γ : F ⟶ G}
    {Δ : F' ⟶ G'} (h : ∀ x, cell (component Γ x) = cell (component Δ x)) : Γ ≍ Δ := by
  subst hF hG
  exact heq_of_eq (Subtype.ext (funext fun x => cell_injective (h x)))

/-- The identity transformation is neutral on the left. -/
theorem Trans.id_comp (F : Trans U V) : (Trans.id U).comp F = F :=
  Trans.ext' (fun _ => Strict.id_comp _) fun p => by
    refine ((Trans.id U).cell_compNat F p).trans ?_
    refine (congrArg₂ (· * right _ ·) (left_id_cell (F.nat p).hom) (Trans.cell_id_nat p)).trans ?_
    rw [map_one, mul_one]

/-- The identity transformation is neutral on the right. -/
theorem Trans.comp_id (F : Trans U V) : F.comp (Trans.id V) = F :=
  Trans.ext' (fun _ => Strict.comp_id _) fun p => by
    refine (F.cell_compNat (Trans.id V) p).trans ?_
    refine (congrArg₂ (left _ · * ·) (Trans.cell_id_nat p) (right_id_cell (F.nat p).hom)).trans ?_
    rw [map_one, one_mul]

/-- The composition of transformations is associative. -/
theorem Trans.comp_assoc (F : Trans U V) (G : Trans V W) (H : Trans W X) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  Trans.ext' (fun _ => Strict.assoc _ _ _) fun {x y} p => by
    refine ((F.comp G).cell_compNat H p).trans ((?_ : _ = _).trans
      (F.cell_compNat (G.comp H) p).symm)
    refine (congrArg₂ (· * right _ ·) (left_comp_apply (F.app x) (G.app x) _)
      (F.cell_compNat G p)).trans ((?_ : _ = _).trans (congrArg₂ (left _ · * ·)
        (G.cell_compNat H p) (right_comp_apply (G.app y) (H.app y) _)).symm)
    rw [map_mul, map_mul, mul_assoc, left_right_apply]

/-- The 2-category of some strict 2-functors that commute with the action. -/
def core (P : M.Fun i j → Prop) (hP : ∀ {U V : M.Fun i j}, P U → P V → ∀ F G : Trans U V,
    Module.Finite k (modifications F G)) : TwoCatCore.{w, u} k where
  Obj := {U : M.Fun i j // P U}
  Hom U V := Trans U.1 V.1
  homFinite U V := ⟨fun F G => hP U.2 V.2 F G⟩
  one U := Trans.id U.1
  mul := Trans.comp
  one_mul := Trans.id_comp
  mul_one := Trans.comp_id
  mul_assoc := Trans.comp_assoc
  left := whiskerLeft
  right := whiskerRight
  left_id F G := Subtype.ext (funext fun x => whiskerLeft_id (F.app x) (G.app x))
  left_comp F _ _ _ Γ Δ := Subtype.ext (funext fun x =>
    whiskerLeft_comp (F.app x) (component Γ x) (component Δ x))
  right_id F G := Subtype.ext (funext fun x => id_whiskerRight (F.app x) (G.app x))
  right_comp Γ Δ G := Subtype.ext (funext fun x =>
    comp_whiskerRight (component Γ x) (component Δ x) (G.app x))
  left_add F _ _ Γ Δ := Subtype.ext (funext fun x =>
    LocallyLinear.whiskerLeft_add (k := k) (F.app x) (component Γ x) (component Δ x))
  left_smul F _ _ c Γ := Subtype.ext (funext fun x =>
    LocallyLinear.whiskerLeft_smul (F.app x) c (component Γ x))
  right_add Γ Δ G := Subtype.ext (funext fun x =>
    LocallyLinear.add_whiskerRight (k := k) (component Γ x) (component Δ x) (G.app x))
  right_smul c Γ G := Subtype.ext (funext fun x =>
    LocallyLinear.smul_whiskerRight c (component Γ x) (G.app x))
  exchange Γ Δ := Subtype.ext (funext fun x => whisker_exchange (component Γ x) (component Δ x))
  one_left Γ := modification_heq (Trans.id_comp _) (Trans.id_comp _) fun x =>
    cell_id_whiskerLeft (component Γ x)
  right_one Γ := modification_heq (Trans.comp_id _) (Trans.comp_id _) fun x =>
    cell_whiskerRight_id (component Γ x)
  mul_left F G _ _ Γ := modification_heq (Trans.comp_assoc _ _ _) (Trans.comp_assoc _ _ _) fun x =>
    cell_comp_whiskerLeft (F.app x) (G.app x) (component Γ x)
  right_mul Γ G H := modification_heq (Trans.comp_assoc _ _ _).symm (Trans.comp_assoc _ _ _).symm
    fun x => cell_whiskerRight_comp (component Γ x) (G.app x) (H.app x)
  left_right F _ _ Γ H := modification_heq (Trans.comp_assoc _ _ _) (Trans.comp_assoc _ _ _)
    fun x => cell_whisker_assoc (F.app x) (component Γ x) (H.app x)

end ActedFamily

end FurtherProofs.MultifusionClassification
