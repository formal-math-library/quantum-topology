/-
Disjoint unions of linear 2-categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Quotient

/-!
# Disjoint unions of linear 2-categories

The objects of some linear strict 2-categories form a linear strict 2-category: between any two of
them there is a zero 1-morphism, and between objects of the same 2-category there are also its
1-morphisms.

## Main definitions

* `FurtherProofs.GrayCategories.union B`: the disjoint union.
* `FurtherProofs.GrayCategories.unionMap`: strict 2-functors between disjoint unions.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {J : Type} (B : J → LinearTwoCat.{w, u} k)

/-- An object of one of the 2-categories. -/
abbrev UnionObj : Type u := Σ j, B j

/-- The 1-morphisms of the disjoint union. -/
inductive UnionObj.Hom : UnionObj B → UnionObj B → Type u
  /-- The zero 1-morphism. -/
  | zero (a b : UnionObj B) : UnionObj.Hom a b
  /-- A 1-morphism of one of the 2-categories. -/
  | of {j : J} {x y : B j} (f : x ⟶ y) : UnionObj.Hom ⟨j, x⟩ ⟨j, y⟩

namespace UnionObj

variable {B} {a b c d : UnionObj B}

namespace Hom

/-- The 2-morphisms. -/
def Two : ∀ {a b : UnionObj B}, Hom B a b → Hom B a b → Type u
  | _, _, .of f, .of g => f ⟶ g
  | _, _, .zero _ _, _ => PUnit
  | _, _, .of _, .zero _ _ => PUnit

instance : ∀ {a b : UnionObj B} (F G : Hom B a b), AddCommGroup (Two F G)
  | _, _, .of f, .of g => inferInstanceAs (AddCommGroup (f ⟶ g))
  | _, _, .zero _ _, _ => inferInstanceAs (AddCommGroup PUnit)
  | _, _, .of _, .zero _ _ => inferInstanceAs (AddCommGroup PUnit)

instance : ∀ {a b : UnionObj B} (F G : Hom B a b), Module k (Two F G)
  | _, _, .of f, .of g => inferInstanceAs (Module k (f ⟶ g))
  | _, _, .zero _ _, _ => inferInstanceAs (Module k PUnit)
  | _, _, .of _, .zero _ _ => inferInstanceAs (Module k PUnit)

instance (G : Hom B a b) : Subsingleton (Two (.zero a b) G) := inferInstanceAs (Subsingleton PUnit)

instance : ∀ {a b : UnionObj B} (F : Hom B a b), Subsingleton (Two F (.zero a b))
  | _, _, .of _ => inferInstanceAs (Subsingleton PUnit)
  | _, _, .zero _ _ => inferInstanceAs (Subsingleton PUnit)

/-- The composition of 2-morphisms. -/
def vcomp : ∀ {a b : UnionObj B} {F G H : Hom B a b}, Two F G → Two G H → Two F H
  | _, _, .of _, .of _, .of _, θ, κ => CategoryStruct.comp (obj := _ ⟶ _) θ κ
  | _, _, .zero _ _, _, _, _, _ => PUnit.unit
  | _, _, .of _, _, .zero _ _, _, _ => PUnit.unit
  | _, _, .of _, .zero _ _, .of _, _, _ => 0

instance category (a b : UnionObj B) : Category.{u} (Hom B a b) where
  Hom := Two
  id
    | .of f => 𝟙 f
    | .zero _ _ => PUnit.unit
  comp := vcomp
  id_comp {F G} θ := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases G with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of g => exact Category.id_comp (obj := _ ⟶ _) θ
  comp_id {F G} θ := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases G with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of g => exact Category.comp_id (obj := _ ⟶ _) θ
  assoc {F G H K} θ κ ρ := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases K with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of l =>
        cases G with
        | zero =>
          cases H with
          | zero => rfl
          | of h => exact Limits.zero_comp (C := _ ⟶ _)
        | of g =>
          cases H with
          | zero => exact (Limits.comp_zero (C := _ ⟶ _)).symm
          | of h => exact Category.assoc (obj := _ ⟶ _) θ κ ρ

instance (a b : UnionObj B) : Preadditive (Hom B a b) where
  homGroup F G := inferInstanceAs (AddCommGroup (Two F G))
  add_comp F G H θ θ' κ := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases H with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of h =>
        cases G with
        | zero => exact (add_zero (0 : Two (.of f) (.of h))).symm
        | of g => exact Preadditive.add_comp (C := _ ⟶ _) _ _ _ θ θ' κ
  comp_add F G H θ κ κ' := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases H with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of h =>
        cases G with
        | zero => exact (add_zero (0 : Two (.of f) (.of h))).symm
        | of g => exact Preadditive.comp_add (C := _ ⟶ _) _ _ _ θ κ κ'

instance (a b : UnionObj B) : Linear k (Hom B a b) where
  homModule F G := inferInstanceAs (Module k (Two F G))
  smul_comp F G H c θ κ := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases H with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of h =>
        cases G with
        | zero => exact (smul_zero (A := Two (.of f) (.of h)) c).symm
        | of g => exact Linear.smul_comp (C := _ ⟶ _) _ _ _ c θ κ
  comp_smul F G H θ c κ := by
    cases F with
    | zero => exact Subsingleton.elim (α := Two _ _) _ _
    | of f =>
      cases H with
      | zero => exact Subsingleton.elim (α := Two _ _) _ _
      | of h =>
        cases G with
        | zero => exact (smul_zero (A := Two (.of f) (.of h)) c).symm
        | of g => exact Linear.comp_smul (C := _ ⟶ _) _ _ _ θ c κ

/-- The spaces of 2-morphisms are finite-dimensional. -/
theorem finite_two (F G : Hom B a b) : Module.Finite k (F ⟶ G) := by
  cases F with
  | zero => exact inferInstanceAs (Module.Finite k PUnit)
  | of f =>
    cases G with
    | zero => exact inferInstanceAs (Module.Finite k PUnit)
    | of g => exact ((B _).locallyLinear.homFinite _ _).1 f g

/-- The identities. -/
def one (a : UnionObj B) : Hom B a a := .of (𝟙 a.2)

/-- The composition of 1-morphisms. -/
def comp : ∀ {a b c : UnionObj B}, Hom B a b → Hom B b c → Hom B a c
  | _, _, _, .of f, .of g => .of (f ≫ g)
  | _, _, _, .zero _ _, _ => .zero _ _
  | _, _, _, .of _, .zero _ _ => .zero _ _

/-- Identities are left units. -/
theorem one_comp (F : Hom B a b) : comp (one a) F = F := by
  cases F with
  | zero => rfl
  | of f => exact congrArg Hom.of (Strict.id_comp f)

/-- Identities are right units. -/
theorem comp_one (F : Hom B a b) : comp F (one b) = F := by
  cases F with
  | zero => rfl
  | of f => exact congrArg Hom.of (Strict.comp_id f)

/-- The composition of 1-morphisms is associative. -/
theorem comp_assoc (F : Hom B a b) (G : Hom B b c) (H : Hom B c d) :
    comp (comp F G) H = comp F (comp G H) := by
  cases F with
  | zero => rfl
  | of f =>
    cases G with
    | zero => rfl
    | of g =>
      cases H with
      | zero => rfl
      | of h => exact congrArg Hom.of (Strict.assoc f g h)

/-- Whiskering on the left. -/
def left : ∀ {a b c : UnionObj B} (F : Hom B a b) {G G' : Hom B b c}, Two G G' →
    Two (comp F G) (comp F G')
  | _, _, _, .of f, .of _, .of _, κ => f ◁ κ
  | _, _, _, .zero _ _, _, _, _ => PUnit.unit
  | _, _, _, .of _, .zero _ _, _, _ => PUnit.unit
  | _, _, _, .of _, .of _, .zero _ _, _ => PUnit.unit

/-- Whiskering on the right. -/
def right : ∀ {a b c : UnionObj B} {F F' : Hom B a b}, Two F F' → ∀ G : Hom B b c,
    Two (comp F G) (comp F' G)
  | _, _, _, .of _, .of _, θ, .of g => θ ▷ g
  | _, _, _, .zero _ _, _, _, _ => PUnit.unit
  | _, _, _, .of _, .zero _ _, _, .of _ => PUnit.unit
  | _, _, _, .of _, .zero _ _, _, .zero _ _ => PUnit.unit
  | _, _, _, .of _, .of _, _, .zero _ _ => PUnit.unit

end Hom

end UnionObj

section

variable {C : LinearTwoCat.{w, u} k} {x y z : C}

/-- Whiskering a zero 2-morphism on the left. -/
private theorem whiskerLeft_zero (f : x ⟶ y) (g g' : y ⟶ z) : f ◁ (0 : g ⟶ g') = 0 := by
  simpa using LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ g')

/-- Whiskering a zero 2-morphism on the right. -/
private theorem zero_whiskerRight (f f' : x ⟶ y) (g : y ⟶ z) : (0 : f ⟶ f') ▷ g = 0 := by
  simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ f') g

end

open UnionObj.Hom in
/-- The disjoint union, in terms of whiskerings. -/
def unionCore : TwoCatCore.{w, u} k where
  Obj := UnionObj B
  Hom := UnionObj.Hom B
  homFinite a b := ⟨finite_two⟩
  one := one
  mul := comp
  one_mul := one_comp
  mul_one := comp_one
  mul_assoc := comp_assoc
  left := left
  right := right
  left_id F G := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => rfl
      | of g => exact whiskerLeft_id f g
  left_comp F G G' G'' κ κ' := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => rfl
      | of g =>
        cases G'' with
        | zero => rfl
        | of g'' =>
          cases G' with
          | zero => exact whiskerLeft_zero f g g''
          | of g' => exact whiskerLeft_comp f κ κ'
  right_id F G := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => rfl
      | of g => exact id_whiskerRight f g
  right_comp {_ _ _ F F' F''} θ θ' G := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => cases F'' <;> rfl
      | of g =>
        cases F'' with
        | zero => rfl
        | of f'' =>
          cases F' with
          | zero => exact zero_whiskerRight f f'' g
          | of f' => exact comp_whiskerRight θ θ' g
  left_add F G G' κ κ' := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => rfl
      | of g =>
        cases G' with
        | zero => rfl
        | of g' => exact LocallyLinear.whiskerLeft_add (k := k) f κ κ'
  left_smul F G G' c κ := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => rfl
      | of g =>
        cases G' with
        | zero => rfl
        | of g' => exact LocallyLinear.whiskerLeft_smul (k := k) f c κ
  right_add {_ _ _ F F'} θ θ' G := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => cases F' <;> rfl
      | of g =>
        cases F' with
        | zero => rfl
        | of f' => exact LocallyLinear.add_whiskerRight (k := k) θ θ' g
  right_smul {_ _ _ F F'} c θ G := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => cases F' <;> rfl
      | of g =>
        cases F' with
        | zero => rfl
        | of f' => exact LocallyLinear.smul_whiskerRight (k := k) c θ g
  exchange {_ _ _ F F' G G'} θ κ := by
    cases F with
    | zero => rfl
    | of f =>
      cases G with
      | zero => cases F' <;> cases G' <;> rfl
      | of g =>
        cases F' with
        | zero => cases G' <;> rfl
        | of f' =>
          cases G' with
          | zero => rfl
          | of g' => exact whisker_exchange θ κ
  one_left {a b F F'} θ := by
    cases F with
    | zero => exact HEq.rfl
    | of f =>
      cases F' with
      | zero => exact HEq.rfl
      | of g =>
        exact (cell_eq_iff.1 ((cell_whiskerLeft _ _).trans (arr_id_horiz _))).2.2.2.2
  right_one {a b F F'} θ := by
    cases F with
    | zero => exact HEq.rfl
    | of f =>
      cases F' with
      | zero => exact HEq.rfl
      | of g =>
        exact (cell_eq_iff.1 ((cell_whiskerRight _ _).trans (horiz_arr_id _))).2.2.2.2
  mul_left F G H H' κ := by
    cases F with
    | zero => exact HEq.rfl
    | of f =>
      cases G with
      | zero => exact HEq.rfl
      | of g =>
        cases H with
        | zero => exact HEq.rfl
        | of h =>
          cases H' with
          | zero => exact HEq.rfl
          | of h' => exact (cell_eq_iff.1 (cell_comp_whiskerLeft f g κ)).2.2.2.2
  right_mul {_ _ _ _ F F'} θ G H := by
    cases F with
    | zero => exact HEq.rfl
    | of f =>
      cases G with
      | zero => cases F' <;> exact HEq.rfl
      | of g =>
        cases F' with
        | zero => cases H <;> exact HEq.rfl
        | of f' =>
          cases H with
          | zero => exact HEq.rfl
          | of h => exact (cell_eq_iff.1 (cell_whiskerRight_comp θ g h)).2.2.2.2
  left_right F G G' κ H := by
    cases F with
    | zero => exact HEq.rfl
    | of f =>
      cases G with
      | zero => exact HEq.rfl
      | of g =>
        cases G' with
        | zero => cases H <;> exact HEq.rfl
        | of g' =>
          cases H with
          | zero => exact HEq.rfl
          | of h => exact (cell_eq_iff.1 (cell_whisker_assoc f κ h)).2.2.2.2

/-- The disjoint union. -/
abbrev union : LinearTwoCat.{w, u} k := (unionCore B).toTwoCat

/-- Strict 2-functors preserve zero 2-morphisms. -/
theorem twoFun_map_zero {C C' : LinearTwoCat.{w, u} k} {φ : C → C'} (Φ : LinearTwoFun C C' φ)
    {x y : C} (f g : x ⟶ y) : (Φ.map x y).map (0 : f ⟶ g) = 0 := by
  have := (Φ.linear x y).1
  exact (Φ.map x y).map_zero f g

/-- Strict 2-functors preserve sums of 2-morphisms. -/
theorem twoFun_map_add {C C' : LinearTwoCat.{w, u} k} {φ : C → C'} (Φ : LinearTwoFun C C' φ)
    {x y : C} {f g : x ⟶ y} (θ κ : f ⟶ g) :
    (Φ.map x y).map (θ + κ) = (Φ.map x y).map θ + (Φ.map x y).map κ := by
  have := (Φ.linear x y).1
  exact (Φ.map x y).map_add

/-- Strict 2-functors preserve multiples of 2-morphisms. -/
theorem twoFun_map_smul {C C' : LinearTwoCat.{w, u} k} {φ : C → C'} (Φ : LinearTwoFun C C' φ)
    {x y : C} {f g : x ⟶ y} (c : k) (θ : f ⟶ g) :
    (Φ.map x y).map (c • θ) = c • (Φ.map x y).map θ := by
  have := (Φ.linear x y).2
  exact (Φ.map x y).map_smul c θ

section

open UnionObj

variable {B} {J' : Type} {B' : J' → LinearTwoCat.{w, u} k} {p : J → J'} {φ : ∀ j, B j → B' (p j)}

variable (φ) in
/-- The map of objects given by maps of the objects of the 2-categories. -/
abbrev unionObj (a : union B) : union B' := ⟨p a.1, φ a.1 a.2⟩

variable (Φ : ∀ j, LinearTwoFun (B j) (B' (p j)) (φ j))

/-- The map of 1-morphisms given by strict 2-functors. -/
def mapHom : ∀ {a b : UnionObj B}, Hom B a b → Hom B' (unionObj φ a) (unionObj φ b)
  | _, _, .zero _ _ => .zero _ _
  | _, _, .of f => .of (((Φ _).map _ _).obj f)

/-- The map of 2-morphisms given by strict 2-functors. -/
def mapTwo : ∀ {a b : UnionObj B} {F G : Hom B a b}, Hom.Two F G → Hom.Two (mapHom Φ F) (mapHom Φ G)
  | _, _, .of _, .of _, θ => ((Φ _).map _ _).map θ
  | _, _, .zero _ _, _, _ => PUnit.unit
  | _, _, .of _, .zero _ _, _ => PUnit.unit

/-- The functor on 1-morphisms given by strict 2-functors. -/
def unionFunctor (a b : union B) : (a ⟶ b) ⥤ (unionObj (B' := B') φ a ⟶ unionObj φ b) where
  obj := mapHom Φ
  map := mapTwo Φ
  map_id F := by
    cases F with
    | zero => rfl
    | of f => exact ((Φ _).map _ _).map_id f
  map_comp {F G H} θ κ := by
    cases F with
    | zero => rfl
    | of f =>
      cases H with
      | zero => rfl
      | of h =>
        cases G with
        | zero => exact twoFun_map_zero (Φ _) f h
        | of g => exact ((Φ _).map _ _).map_comp θ κ

/-- The strict 2-functor of disjoint unions given by strict 2-functors. -/
def unionMap : LinearTwoFun (union B) (union B') (unionObj φ) :=
  mkTwoFun _ (unionFunctor Φ)
    (fun a b => by
      refine ⟨⟨fun {F G θ κ} => ?_⟩, ⟨fun {F G} θ c => ?_⟩⟩
      · cases F with
        | zero => rfl
        | of f =>
          cases G with
          | zero => rfl
          | of g => exact twoFun_map_add (Φ _) θ κ
      · cases F with
        | zero => rfl
        | of f =>
          cases G with
          | zero => rfl
          | of g => exact twoFun_map_smul (Φ _) c θ)
    (fun a => congrArg Hom.of ((Φ a.1).map_id a.2))
    (fun F G => by
      cases F with
      | zero => rfl
      | of f =>
        cases G with
        | zero => rfl
        | of g => exact congrArg Hom.of ((Φ _).map_comp f g))
    (fun F G G' κ => by
      cases F with
      | zero => exact HEq.rfl
      | of f =>
        cases G with
        | zero => exact HEq.rfl
        | of g =>
          cases G' with
          | zero => exact HEq.rfl
          | of g' =>
            exact (conj_eqToHom_iff_heq _ _ ((Φ _).map_comp f g) ((Φ _).map_comp f g')).1
              ((Φ _).map_whiskerLeft f κ))
    (fun {_ _ _ F F'} θ G => by
      cases F with
      | zero => exact HEq.rfl
      | of f =>
        cases F' with
        | zero => cases G <;> exact HEq.rfl
        | of f' =>
          cases G with
          | zero => exact HEq.rfl
          | of g =>
            exact (conj_eqToHom_iff_heq _ _ ((Φ _).map_comp f g) ((Φ _).map_comp f' g)).1
              ((Φ _).map_whiskerRight θ g))

variable (B) in
/-- An object of one of the 2-categories as an object of the disjoint union. -/
abbrev inObj (j : J) (x : B j) : union B := ⟨j, x⟩

variable (B) in
/-- The inclusion of one of the 2-categories, on 1-morphisms. -/
def inclusion (j : J) (x y : B j) : (x ⟶ y) ⥤ (inObj B j x ⟶ inObj B j y) where
  obj f := Hom.of f
  map θ := θ

/-- Equal 2-morphisms are equal in the disjoint union. -/
theorem cell_inclusion {j : J} {x y x' y' : B j} {f g : x ⟶ y} {f' g' : x' ⟶ y'} {θ : f ⟶ g}
    {θ' : f' ⟶ g'} (h : cell θ = cell θ') :
    cell (B := union B) ((inclusion B j x y).map θ) = cell ((inclusion B j x' y').map θ') := by
  obtain ⟨rfl, rfl, h₁, h₂, h₃⟩ := cell_eq_iff.1 h
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rw [eq_of_heq h₃]

/-- The zero 1-morphism. -/
abbrev zeroHom (a b : union B) : a ⟶ b := Hom.zero a b

/-- The zero 1-morphisms between equal objects are equal. -/
theorem arr_zeroHom {a b a' b' : union B} (ha : a = a') (hb : b = b') :
    arr (zeroHom a b) = arr (zeroHom a' b') := by
  subst ha hb
  rfl

/-- The inclusion preserves composites. -/
theorem cell_inclusion_comp {j : J} {x y : B j} {f g g' h : x ⟶ y} (θ : f ⟶ g) (e : g = g')
    (κ : g' ⟶ h) : cell (B := union B) ((inclusion B j x y).map (θ ≫ eqToHom e ≫ κ)) =
      cell ((inclusion B j x y).map θ) ++ cell ((inclusion B j x y).map κ) := by
  subst e
  rw [eqToHom_refl, Category.id_comp, Functor.map_comp, cell_comp]

/-- Strict 2-functors that agree on 2-morphisms give the same 2-functor of disjoint unions. -/
theorem cell_unionMap_congr {ψ : ∀ j, B j → B' (p j)} {Ψ : ∀ j, LinearTwoFun (B j) (B' (p j)) (ψ j)}
    (h : ∀ j {x y : B j} {f g : x ⟶ y} (θ : f ⟶ g),
      cell (((Φ j).map x y).map θ) = cell (((Ψ j).map x y).map θ))
    {a b : union B} {F G : a ⟶ b} (α : F ⟶ G) :
    cell (((unionMap Φ).map a b).map α) = cell (((unionMap Ψ).map a b).map α) := by
  obtain rfl : φ = ψ := funext fun j => funext fun x => (cell_eq_iff.1 (h j (𝟙 (𝟙 x)))).1
  obtain rfl : Φ = Ψ := funext fun j => twoFun_ext (h j)
  rfl

/-- Composites of strict 2-functors of disjoint unions. -/
theorem unionMap_map_map {J'' : Type} {B'' : J'' → LinearTwoCat.{w, u} k} {q : J' → J''}
    {ψ : ∀ j, B' j → B'' (q j)} (Ψ : ∀ j, LinearTwoFun (B' j) (B'' (q j)) (ψ j))
    {a b : union B} {F G : a ⟶ b} (α : F ⟶ G) :
    cell (((unionMap Ψ).map _ _).map (((unionMap Φ).map a b).map α)) =
      cell (((unionMap fun j => (Φ j).comp (Ψ (p j))).map a b).map α) := by
  cases F <;> cases G <;> rfl

/-- The identity as a strict 2-functor of disjoint unions. -/
theorem unionMap_id {a b : union B} {F G : a ⟶ b} (α : F ⟶ G) :
    cell (((unionMap (p := fun j => j) fun j => LinearTwoFun.id (B j)).map a b).map α) =
      cell α := by
  cases F <;> cases G <;> rfl

end

end FurtherProofs.GrayCategories
