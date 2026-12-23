/-
The 2-category of free left modules over a coherent algebroid.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Coherence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Lifts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transformations

/-!
# Free left modules over an algebroid

Let `A` be an algebroid in a linear Gray monoid `D`.  The free left module on an object `s` of `D`
at an element `l` has the values `A g l ⊗ s`.  Homomorphisms of free left modules are families of
1-morphisms that commute with the actions up to isomorphisms, which respect the associators.

## Main definitions

* `Algebroid.ModuleHom A X Y`: homomorphisms of free left modules.
* `Algebroid.ModuleHom.maps p q`: the 2-morphisms between homomorphisms.
* `Algebroid.moduleCore hA`: the 2-category of free left modules over a coherent algebroid.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun left_comp_apply right_comp_apply
  left_right_apply)
open GrayCategories (TwoCatCore)

namespace Algebroid

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  (A : Algebroid D G)

/-- The multiplication of an algebroid, between products of its objects. -/
def mulHom (g h l : G) : D.tensor (A.obj g h) (A.obj h l) ⟶ A.obj g l :=
  castArr (A.mul g h l).hom (A.mul_left g h l) (A.mul_right g h l)

/-- The value at `g` of the free left module on the object `X.2` at `X.1`. -/
abbrev value (X : G × D.hom 0 0) (g : G) : D.hom 0 0 := D.tensor (A.obj g X.1) X.2

/-- The action on a free left module. -/
def action (X : G × D.hom 0 0) (g h : G) : D.tensor (A.obj g h) (A.value X h) ⟶ A.value X g :=
  castArr (((D.right X.2).map _ _).obj (A.mulHom g h X.1)) (D.tensor_assoc _ _ _) rfl

/-- The associator of a free left module, in words. -/
noncomputable def associator (X : G × D.hom 0 0) (g h l : G) : Cells (D.hom 0 0) :=
  tensorRight D X.2 (Cells.cell (A.assoc g h l X.1).hom)

/-- The source of an associator. -/
theorem assoc_src (g h l m : G) : (A.assoc g h l m).src =
    D.tensor (A.obj g h) (D.tensor (A.obj h l) (A.obj l m)) :=
  (congrArg Quiver.Total.left (A.assoc_cod g h l m)).trans ((left_hcomp _ _).trans
    (congrArg (D.tensor _) (A.mul_left h l m)))

/-- The target of an associator. -/
theorem assoc_tgt (g h l m : G) : (A.assoc g h l m).tgt = A.obj g m :=
  (congrArg Quiver.Total.right (A.assoc_cod g h l m)).trans ((right_hcomp
    ((congrArg (D.tensor _) (A.mul_right h l m)).trans (A.mul_left g h m).symm)).trans
      (A.mul_right g h m))

/-- A homomorphism of free left modules. -/
structure ModuleHom (X Y : G × D.hom 0 0) where
  /-- The values. -/
  app (g : G) : A.value X g ⟶ A.value Y g
  /-- They commute with the actions. -/
  nat (g h : G) : A.action X g h ≫ app g ≅
    ((D.left (A.obj g h)).map _ _).obj (app h) ≫ A.action Y g h
  /-- The commutation is associative. -/
  nat_mul (g h l : G) :
    left (((D.right (A.value X l)).map _ _).obj (A.mulHom g h l)) (Cells.cell (nat g l).hom) *
        (right (A.action Y g l) (Cells.cross D (A.mulHom g h l) (app l)) *
        left (((D.left (A.obj g h)).map _ _).obj (((D.left (A.obj h l)).map _ _).obj (app l)))
          (A.associator Y g h l)) =
      right (app g) (A.associator X g h l) *
        (left (((D.left (A.obj g h)).map _ _).obj (A.action X h l)) (Cells.cell (nat g h).hom) *
        right (A.action Y g h) (tensorLeft D (A.obj g h) (Cells.cell (nat h l).hom)))

namespace ModuleHom

variable {A} {X Y Z T : G × D.hom 0 0}

/-- Homomorphisms with the same values and the same commutation are equal. -/
@[ext]
theorem ext' {p q : A.ModuleHom X Y} (h : ∀ g, p.app g = q.app g)
    (h' : ∀ g h, Cells.cell (p.nat g h).hom = Cells.cell (q.nat g h).hom) : p = q := by
  obtain ⟨a, n, _⟩ := p
  obtain ⟨a', n', _⟩ := q
  obtain rfl : a = a' := funext h
  obtain rfl : @n = @n' := by
    funext g h
    exact Iso.ext (Cells.cell_injective (h' g h))
  rfl

/-- Whiskering with an identity on the left changes nothing. -/
theorem left_id_of_eq {B : Type*} [Bicategory B] [Strict B] {a b c : B} (h : a = b) {f g : b ⟶ c}
    (η : f ⟶ g) : left (𝟙 a) (Cells.cell η) = Cells.cell η := by
  subst h
  exact Cells.left_id_cell η

/-- Whiskering with an identity on the right changes nothing. -/
theorem right_id_of_eq {B : Type*} [Bicategory B] [Strict B] {a b c : B} (h : b = c) {f g : a ⟶ b}
    (η : f ⟶ g) : right (𝟙 c) (Cells.cell η) = Cells.cell η := by
  subst h
  exact Cells.right_id_cell η

variable (X) in
/-- The identity. -/
protected def id : A.ModuleHom X X where
  app g := 𝟙 (A.value X g)
  nat g h := eqToIso (by rw [(D.left _).map_id, Strict.comp_id, Strict.id_comp])
  nat_mul g h l := by
    simp only [eqToIso.hom, Cells.cell_eqToHom, map_one, one_mul, mul_one, Cells.cross_id_right,
      (D.left _).map_id]
    have h₁ : D.tensor (A.obj g h) (D.tensor (A.obj h l) (A.value X l)) =
        D.tensor (A.assoc g h l X.1).src X.2 := by
      rw [A.assoc_src, D.tensor_assoc, D.tensor_assoc]
    have h₂ : D.tensor (A.assoc g h l X.1).tgt X.2 = A.value X g :=
      congrArg (D.tensor · X.2) (A.assoc_tgt g h l X.1)
    exact (left_id_of_eq h₁ _).trans (right_id_of_eq h₂ _).symm

/-- The commutation of the identity, in words. -/
theorem cell_id_nat (g h : G) : Cells.cell ((ModuleHom.id (A := A) X).nat g h).hom = 1 := by
  exact Cells.cell_eqToHom (f := A.action X g h ≫ 𝟙 _)
    (g := ((D.left (A.obj g h)).map _ _).obj (𝟙 _) ≫ A.action X g h)
    (by rw [(D.left _).map_id, Strict.comp_id, Strict.id_comp])

/-- The commutation of a composite. -/
def compNat (p : A.ModuleHom X Y) (q : A.ModuleHom Y Z) (g h : G) :
    A.action X g h ≫ p.app g ≫ q.app g ≅
      ((D.left (A.obj g h)).map _ _).obj (p.app h ≫ q.app h) ≫ A.action Z g h :=
  eqToIso (Strict.assoc _ _ _).symm ≪≫ whiskerRightIso (p.nat g h) _ ≪≫
    eqToIso (Strict.assoc _ _ _) ≪≫ whiskerLeftIso _ (q.nat g h) ≪≫
      eqToIso ((Strict.assoc _ _ _).symm.trans
        (congrArg (· ≫ A.action Z g h) ((D.left _).map_comp _ _).symm))

/-- The commutation of a composite, in words. -/
theorem cell_compNat (p : A.ModuleHom X Y) (q : A.ModuleHom Y Z) (g h : G) :
    Cells.cell (p.compNat q g h).hom = right (q.app g) (Cells.cell (p.nat g h).hom) *
      left (((D.left (A.obj g h)).map _ _).obj (p.app h)) (Cells.cell (q.nat g h).hom) := by
  simp only [compNat, Iso.trans_hom, Cells.cell_comp, eqToIso.hom, Cells.cell_eqToHom, one_mul,
    mul_one, whiskerLeftIso_hom, whiskerRightIso_hom, Cells.left_cell, Cells.right_cell]

/-- Whiskering depends only on the 1-morphism with its ends. -/
theorem left_of_arr {B : Type*} [Bicategory B] {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : arr f = arr f') : left f = left f' := by
  cases h
  rfl

/-- Tensoring a 1-morphism with two objects on the left, under whiskering. -/
theorem left_left_tensor (x y : D.hom 0 0) {a b : D.hom 0 0} (p : a ⟶ b) :
    left (((D.left (D.tensor x y)).map a b).obj p) =
      left (((D.left x).map _ _).obj (((D.left y).map a b).obj p)) :=
  left_of_arr (leftArr_leftArr D x y (arr p)).symm

/-- The composite of two homomorphisms. -/
def comp (p : A.ModuleHom X Y) (q : A.ModuleHom Y Z) : A.ModuleHom X Z where
  app g := p.app g ≫ q.app g
  nat := p.compNat q
  nat_mul g h l := by
    have e₁ := Cells.exchange (D.interchange (A.mulHom g h l) (p.app l)).hom (q.nat g l).hom
    have e₂ := Cells.exchange (((D.left (A.obj g h)).map _ _).map (p.nat h l).hom) (q.nat g h).hom
    have hp := congrArg (right (q.app g)) (p.nat_mul g h l)
    have hq := congrArg (left (((D.left (A.obj g h)).map _ _).obj
      (((D.left (A.obj h l)).map _ _).obj (p.app l)))) (q.nat_mul g h l)
    rw [cell_compNat, cell_compNat, cell_compNat, Cells.cross_comp_right]
    simp only [map_mul, (D.left _).map_comp, left_comp_apply, right_comp_apply, mul_assoc,
      Cells.mapFun_left, Cells.mapFun_right, left_left_tensor, left_right_apply, Cells.cross,
      Cells.mapFun_cell] at e₁ e₂ hp hq ⊢
    have e₁' := fun x => (mul_assoc _ _ x).symm.trans ((congrArg (· * x) e₁).trans
      (mul_assoc _ _ x))
    have e₂' := fun x => (mul_assoc _ _ x).symm.trans ((congrArg (· * x) e₂).trans
      (mul_assoc _ _ x))
    have hp' := fun x => (mul_assoc _ _ x).symm.trans ((congrArg (· * x) hp).trans
      (mul_assoc _ _ x))
    simp only [mul_assoc] at hp'
    rw [e₁', hq, hp', e₂']

/-- The maps of two homomorphisms: families of 2-morphisms that commute with the actions. -/
def maps (p q : A.ModuleHom X Y) : Submodule k (∀ g, p.app g ⟶ q.app g) where
  carrier := {κ | ∀ g h, A.action X g h ◁ κ g ≫ (q.nat g h).hom =
    (p.nat g h).hom ≫ ((D.left (A.obj g h)).map _ _).map (κ h) ▷ A.action Y g h}
  zero_mem' g h := by
    have := ((D.left (l := 0) (A.obj g h)).linear (A.value X h) (A.value Y h)).1
    have e := LocallyLinear.smul_whiskerRight (0 : k)
      (0 : ((D.left (A.obj g h)).map _ _).obj (p.app h) ⟶ ((D.left (A.obj g h)).map _ _).obj
        (q.app h)) (A.action Y g h)
    have e' := LocallyLinear.whiskerLeft_smul (A.action X g h) (0 : k) (0 : p.app g ⟶ q.app g)
    rw [zero_smul, zero_smul] at e e'
    rw [Pi.zero_apply, Pi.zero_apply, Functor.map_zero, e, e', Limits.zero_comp, Limits.comp_zero]
  add_mem' {κ κ'} e e' g h := by
    have := ((D.left (l := 0) (A.obj g h)).linear (A.value X h) (A.value Y h)).1
    rw [Pi.add_apply, Pi.add_apply, Functor.map_add, LocallyLinear.add_whiskerRight (k := k),
      LocallyLinear.whiskerLeft_add (k := k), Preadditive.add_comp, Preadditive.comp_add, e, e']
  smul_mem' c κ e g h := by
    have := ((D.left (l := 0) (A.obj g h)).linear (A.value X h) (A.value Y h)).1
    have := ((D.left (l := 0) (A.obj g h)).linear (A.value X h) (A.value Y h)).2
    rw [Pi.smul_apply, Pi.smul_apply, Functor.map_smul, LocallyLinear.smul_whiskerRight,
      LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, e]

section

variable {p q r : A.ModuleHom X Y}

/-- Maps by their elements. -/
theorem mem_maps {κ : ∀ g, p.app g ⟶ q.app g} (h : ∀ g h,
    left (A.action X g h) (Cells.cell (κ g)) * Cells.cell (q.nat g h).hom =
      Cells.cell (p.nat g h).hom *
        right (A.action Y g h) (tensorLeft D (A.obj g h) (Cells.cell (κ h)))) : κ ∈ maps p q :=
  fun g h' => Cells.cell_injective (by
    rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, h]
    rfl)

/-- Maps commute with the actions, in words. -/
theorem cell_maps (κ : maps p q) (g h : G) :
    left (A.action X g h) (Cells.cell (κ.1 g)) * Cells.cell (q.nat g h).hom =
      Cells.cell (p.nat g h).hom *
        right (A.action Y g h) (tensorLeft D (A.obj g h) (Cells.cell (κ.1 h))) := by
  rw [Cells.mapFun_cell, Cells.left_cell, Cells.right_cell, ← Cells.cell_comp, ← Cells.cell_comp,
    κ.2]

end

instance : Category.{u} (A.ModuleHom X Y) where
  Hom p q := maps p q
  id p := ⟨fun g => 𝟙 (p.app g), mem_maps fun g h => by
    simp only [Cells.cell_id, map_one, one_mul, mul_one]⟩
  comp {p q r} κ κ' := ⟨fun g => κ.1 g ≫ κ'.1 g, mem_maps fun g h => by
    simp only [Cells.cell_comp, map_mul]
    rw [mul_assoc, cell_maps, ← mul_assoc, cell_maps, mul_assoc]⟩
  id_comp κ := Subtype.ext (funext fun g => Category.id_comp _)
  comp_id κ := Subtype.ext (funext fun g => Category.comp_id _)
  assoc κ κ' κ'' := Subtype.ext (funext fun g => Category.assoc _ _ _)

instance : Preadditive (A.ModuleHom X Y) where
  homGroup p q := inferInstanceAs (AddCommGroup (maps p q))
  add_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (funext fun _ => Preadditive.comp_add _ _ _ _ _ _)

instance : Linear k (A.ModuleHom X Y) where
  homModule p q := inferInstanceAs (Module k (maps p q))
  smul_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (funext fun _ => Linear.comp_smul _ _ _ _ _ _)

/-- The value of a map of homomorphisms. -/
abbrev component {p q : A.ModuleHom X Y} (κ : p ⟶ q) (g : G) : p.app g ⟶ q.app g := κ.1 g

/-- Whiskering on the left. -/
def whiskerLeft (p : A.ModuleHom X Y) {q q' : A.ModuleHom Y Z} (κ : q ⟶ q') :
    p.comp q ⟶ p.comp q' :=
  ⟨fun g => p.app g ◁ component κ g, mem_maps fun g h => by
    have e (g : G) : Cells.cell (f := (p.comp q).app g) (g := (p.comp q').app g)
      (p.app g ◁ component κ g) = left (p.app g) (Cells.cell (component κ g)) :=
        (Cells.left_cell _ _).symm
    have e' := Cells.exchange (p.nat g h).hom (component κ g)
    rw [left_comp_apply, left_comp_apply] at e'
    refine (congrArg (_ * ·) (p.cell_compNat q' g h)).trans ((?_ : _ = _).trans
        (congrArg (· * _) (p.cell_compNat q g h)).symm)
    rw [e, e, ← mul_assoc, e', mul_assoc, ← map_mul, cell_maps, map_mul, mul_assoc,
      Cells.mapFun_left, left_right_apply]
    rfl⟩

/-- Whiskering on the right. -/
def whiskerRight {p p' : A.ModuleHom X Y} (κ : p ⟶ p') (q : A.ModuleHom Y Z) :
    p.comp q ⟶ p'.comp q :=
  ⟨fun g => component κ g ▷ q.app g, mem_maps fun g h => by
    have e (g : G) : Cells.cell (f := (p.comp q).app g) (g := (p'.comp q).app g)
      (component κ g ▷ q.app g) = right (q.app g) (Cells.cell (component κ g)) :=
        (Cells.right_cell _ _).symm
    have e' := Cells.exchange (((D.left (A.obj g h)).map _ _).map (component κ h)) (q.nat g h).hom
    rw [right_comp_apply, right_comp_apply] at e'
    refine (congrArg (_ * ·) (p'.cell_compNat q g h)).trans ((?_ : _ = _).trans
        (congrArg (· * _) (p.cell_compNat q g h)).symm)
    rw [e, e, ← mul_assoc, left_right_apply, ← map_mul, cell_maps, map_mul, mul_assoc,
      mul_assoc, Cells.mapFun_right, e']
    rfl⟩

/-- Maps with equal ends are equal if their values are. -/
theorem maps_heq {p q p' q' : A.ModuleHom X Y} (hp : p = p') (hq : q = q') {κ : p ⟶ q}
    {κ' : p' ⟶ q'} (h : ∀ g, Cells.cell (component κ g) = Cells.cell (component κ' g)) :
    κ ≍ κ' := by
  subst hp hq
  exact heq_of_eq (Subtype.ext (funext fun g => Cells.cell_injective (h g)))

/-- The identity is neutral on the left. -/
theorem id_comp (p : A.ModuleHom X Y) : (ModuleHom.id X).comp p = p :=
  ext' (fun _ => Strict.id_comp _) fun g h => by
    refine ((ModuleHom.id X).cell_compNat p g h).trans ?_
    rw [cell_id_nat, map_one, one_mul]
    exact (congrArg (left · _) ((D.left _).map_id _)).trans (Cells.left_id_cell _)

/-- The identity is neutral on the right. -/
theorem comp_id (p : A.ModuleHom X Y) : p.comp (ModuleHom.id Y) = p :=
  ext' (fun _ => Strict.comp_id _) fun g h => by
    refine (p.cell_compNat (ModuleHom.id Y) g h).trans ?_
    rw [cell_id_nat, map_one, mul_one]
    exact Cells.right_id_cell _

/-- The composition is associative. -/
theorem comp_assoc (p : A.ModuleHom X Y) (q : A.ModuleHom Y Z) (r : A.ModuleHom Z T) :
    (p.comp q).comp r = p.comp (q.comp r) :=
  ext' (fun _ => Strict.assoc _ _ _) fun g h => by
    refine ((p.comp q).cell_compNat r g h).trans ((?_ : _ = _).trans
      (p.cell_compNat (q.comp r) g h).symm)
    have e : left (((D.left (A.obj g h)).map _ _).obj ((p.comp q).app h)) =
        (left (((D.left (A.obj g h)).map _ _).obj (p.app h))).comp
          (left (((D.left (A.obj g h)).map _ _).obj (q.app h))) :=
      (congrArg left ((D.left _).map_comp _ _)).trans (Cells.left_comp _ _)
    have e' : right ((q.comp r).app g) = (right (r.app g)).comp (right (q.app g)) :=
      Cells.right_comp _ _
    refine (congrArg₂ (right (r.app g) · * · (Cells.cell (r.nat g h).hom)) (p.cell_compNat q g h)
      e).trans ((?_ : _ = _).trans (congrArg₂ (· (Cells.cell (p.nat g h).hom) * left _ ·) e'
        (q.cell_compNat r g h)).symm)
    rw [map_mul, map_mul, mul_assoc, MonoidHom.comp_apply, MonoidHom.comp_apply, left_right_apply]

end ModuleHom

variable {A}

/-- The actions of a coherent algebroid have sections up to isomorphism. -/
theorem IsCoherent.exists_section (hA : A.IsCoherent) (X : G × D.hom 0 0) (g : G) :
    ∃ s : A.value X g ⟶ D.tensor (A.obj g X.1) (A.value X X.1),
      Nonempty (s ≫ A.action X g X.1 ≅ 𝟙 _) := by
  obtain ⟨η, ρ, h, -, -⟩ := hA.exists_unit X.1
  obtain ⟨h₁, h₂, h₃⟩ := h g
  have e : (leftArr D (A.obj g X.1) (arr η)).right = (A.mul g X.1 X.1).left :=
    (A.mul_left _ _ _).symm
  refine ⟨castArr (((D.right X.2).map _ _).obj (((D.left (A.obj g X.1)).map _ _).obj η))
    (congrArg (D.tensor · X.2) (D.tensor_unit _)) (D.tensor_assoc _ _ _),
    ⟨castIso (((D.right X.2).map _ _).mapIso (asIso (ρ g).hom)) ?_ ?_⟩⟩
  · refine (congrArg (rightArr D X.2) h₁).trans ((rightArr_hcomp_of D X.2 e).trans ?_)
    exact ((arr_comp_eq _ _).trans (congrArg₂ hcomp (arr_castArr _ _ _) ((arr_castArr _ _ _).trans
      (congrArg (rightArr D X.2) (arr_castArr _ _ _))))).symm
  · exact (congrArg (rightArr D X.2) h₂).trans (congrArg arr ((D.right X.2).map_id _))

/-- The spaces of maps are finite-dimensional. -/
theorem IsCoherent.finite_maps (hA : A.IsCoherent) {X Y : G × D.hom 0 0} (p q : A.ModuleHom X Y) :
    Module.Finite k (ModuleHom.maps p q) := by
  have := (LocallyLinear.homFinite (k := k) (A.value X X.1) (A.value Y X.1)).finiteDimensional_hom
    (p.app X.1) (q.app X.1)
  refine Module.Finite.of_injective ((LinearMap.proj X.1).comp (ModuleHom.maps p q).subtype)
    fun κ κ' e => Subtype.ext (funext fun g => ?_)
  obtain ⟨s, ⟨θ⟩⟩ := hA.exists_section X g
  have e₁ : A.action X g X.1 ◁ κ.1 g = A.action X g X.1 ◁ κ'.1 g :=
    (cancel_mono (q.nat g X.1).hom).1 ((κ.2 g X.1).trans ((congrArg
      (fun t : p.app X.1 ⟶ q.app X.1 => (p.nat g X.1).hom ≫ ((D.left _).map _ _).map t ▷ _) e).trans
        (κ'.2 g X.1).symm))
  have e₂ : (s ≫ A.action X g X.1) ◁ κ.1 g = (s ≫ A.action X g X.1) ◁ κ'.1 g := by
    rw [comp_whiskerLeft, comp_whiskerLeft, e₁]
  have e₃ : 𝟙 _ ◁ κ.1 g = 𝟙 _ ◁ κ'.1 g := by
    refine (cancel_epi (θ.hom ▷ p.app g)).1 ?_
    rw [← whisker_exchange, ← whisker_exchange, e₂]
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at e₃

/-- The 2-category of free left modules over a coherent algebroid. -/
def moduleCore (hA : A.IsCoherent) : TwoCatCore.{w, u} k where
  Obj := G × D.hom 0 0
  Hom := A.ModuleHom
  homFinite _ _ := ⟨fun p q => hA.finite_maps p q⟩
  one := ModuleHom.id
  mul := ModuleHom.comp
  one_mul := ModuleHom.id_comp
  mul_one := ModuleHom.comp_id
  mul_assoc := ModuleHom.comp_assoc
  left := ModuleHom.whiskerLeft
  right := ModuleHom.whiskerRight
  left_id p q := Subtype.ext (funext fun g => whiskerLeft_id (p.app g) (q.app g))
  left_comp p _ _ _ κ κ' := Subtype.ext (funext fun g =>
    whiskerLeft_comp (p.app g) (ModuleHom.component κ g) (ModuleHom.component κ' g))
  right_id p q := Subtype.ext (funext fun g => id_whiskerRight (p.app g) (q.app g))
  right_comp κ κ' q := Subtype.ext (funext fun g =>
    comp_whiskerRight (ModuleHom.component κ g) (ModuleHom.component κ' g) (q.app g))
  left_add p _ _ κ κ' := Subtype.ext (funext fun g =>
    LocallyLinear.whiskerLeft_add (k := k) (p.app g) (ModuleHom.component κ g)
      (ModuleHom.component κ' g))
  left_smul p _ _ c κ := Subtype.ext (funext fun g =>
    LocallyLinear.whiskerLeft_smul (p.app g) c (ModuleHom.component κ g))
  right_add κ κ' q := Subtype.ext (funext fun g =>
    LocallyLinear.add_whiskerRight (k := k) (ModuleHom.component κ g) (ModuleHom.component κ' g)
      (q.app g))
  right_smul c κ q := Subtype.ext (funext fun g =>
    LocallyLinear.smul_whiskerRight c (ModuleHom.component κ g) (q.app g))
  exchange κ κ' := Subtype.ext (funext fun g =>
    whisker_exchange (ModuleHom.component κ g) (ModuleHom.component κ' g))
  one_left κ := ModuleHom.maps_heq (ModuleHom.id_comp _) (ModuleHom.id_comp _) fun g =>
    Cells.cell_id_whiskerLeft (ModuleHom.component κ g)
  right_one κ := ModuleHom.maps_heq (ModuleHom.comp_id _) (ModuleHom.comp_id _) fun g =>
    Cells.cell_whiskerRight_id (ModuleHom.component κ g)
  mul_left p q _ _ κ := ModuleHom.maps_heq (ModuleHom.comp_assoc _ _ _)
    (ModuleHom.comp_assoc _ _ _) fun g =>
      Cells.cell_comp_whiskerLeft (p.app g) (q.app g) (ModuleHom.component κ g)
  right_mul κ q r := ModuleHom.maps_heq (ModuleHom.comp_assoc _ _ _).symm
    (ModuleHom.comp_assoc _ _ _).symm fun g =>
      Cells.cell_whiskerRight_comp (ModuleHom.component κ g) (q.app g) (r.app g)
  left_right p _ _ κ r := ModuleHom.maps_heq (ModuleHom.comp_assoc _ _ _)
    (ModuleHom.comp_assoc _ _ _) fun g =>
      Cells.cell_whisker_assoc (p.app g) (ModuleHom.component κ g) (r.app g)

end Algebroid

end FurtherProofs.MultifusionClassification
