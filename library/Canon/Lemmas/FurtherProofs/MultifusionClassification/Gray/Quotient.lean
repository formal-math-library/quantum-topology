/-
Quotients of linear strict 2-categories by ideals of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.StrictFunctors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore

/-!
# Quotients of linear 2-categories

An ideal of a linear strict 2-category is a family of subspaces of the spaces of 2-morphisms that
is closed under vertical composition and whiskering with all 2-morphisms and 1-morphisms.  The
quotient has the same objects and 1-morphisms; here it is taken on some of the objects only.

## Main definitions

* `FurtherProofs.GrayCategories.TwoIdeal B`: ideals.
* `FurtherProofs.GrayCategories.TwoIdeal.quotient I P`: the quotient on the objects with `P`.
* `FurtherProofs.GrayCategories.TwoIdeal.quotientFun`: functors between quotients.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k]

/-- An ideal of 2-morphisms of a linear 2-category. -/
structure TwoIdeal (B : LinearTwoCat.{w, u} k) where
  /-- The spaces of 2-morphisms of the ideal. -/
  mem {x y : B} (f g : x ⟶ y) : Submodule k (f ⟶ g)
  /-- Composites with 2-morphisms in front belong to it. -/
  comp_left {x y : B} {f g h : x ⟶ y} (θ : f ⟶ g) {κ : g ⟶ h} (hκ : κ ∈ mem g h) :
    θ ≫ κ ∈ mem f h
  /-- Composites with 2-morphisms behind belong to it. -/
  comp_right {x y : B} {f g h : x ⟶ y} {θ : f ⟶ g} (hθ : θ ∈ mem f g) (κ : g ⟶ h) :
    θ ≫ κ ∈ mem f h
  /-- Whiskerings on the left belong to it. -/
  whiskerLeft {x y z : B} (f : x ⟶ y) {g h : y ⟶ z} {θ : g ⟶ h} (hθ : θ ∈ mem g h) :
    f ◁ θ ∈ mem (f ≫ g) (f ≫ h)
  /-- Whiskerings on the right belong to it. -/
  whiskerRight {x y z : B} {f g : x ⟶ y} {θ : f ⟶ g} (hθ : θ ∈ mem f g) (h : y ⟶ z) :
    θ ▷ h ∈ mem (f ≫ h) (g ≫ h)

section

variable {B : Type u} [Bicategory.{u, u} B] [Strict B] {x y z t : B}

/-- Whiskering on the left with a composite. -/
theorem cell_comp_whiskerLeft (f : x ⟶ y) (g : y ⟶ z) {h h' : z ⟶ t} (κ : h ⟶ h') :
    cell ((f ≫ g) ◁ κ) = cell (f ◁ g ◁ κ) := by
  rw [cell_whiskerLeft, cell_whiskerLeft, cell_whiskerLeft, arr_comp, horiz_assoc]

/-- Whiskering on the right with a composite. -/
theorem cell_whiskerRight_comp {f f' : x ⟶ y} (θ : f ⟶ f') (g : y ⟶ z) (h : z ⟶ t) :
    cell (θ ▷ (g ≫ h)) = cell (θ ▷ g ▷ h) := by
  rw [cell_whiskerRight, cell_whiskerRight, cell_whiskerRight, arr_comp, horiz_assoc]

/-- The two whiskerings commute. -/
theorem cell_whisker_assoc (f : x ⟶ y) {g g' : y ⟶ z} (κ : g ⟶ g') (h : z ⟶ t) :
    cell ((f ◁ κ) ▷ h) = cell (f ◁ κ ▷ h) := by
  rw [cell_whiskerRight, cell_whiskerLeft, cell_whiskerLeft, cell_whiskerRight, horiz_assoc]

end

namespace TwoIdeal

variable {B : LinearTwoCat.{w, u} k} (I : TwoIdeal B) {x y z : B}

/-- A 2-morphism of the quotient. -/
abbrev Hom₂ (f g : x ⟶ y) : Type u := (f ⟶ g) ⧸ I.mem f g

/-- The class of a 2-morphism. -/
abbrev proj {f g : x ⟶ y} (θ : f ⟶ g) : I.Hom₂ f g := Submodule.Quotient.mk θ

/-- The composition of the quotient. -/
def comp {f g h : x ⟶ y} (θ : I.Hom₂ f g) (κ : I.Hom₂ g h) : I.Hom₂ f h :=
  Quotient.map₂ (fun θ κ => θ ≫ κ) (fun θ θ' hθ κ κ' hκ => by
    rw [← Quotient.eq_iff_equiv] at hθ hκ ⊢
    have hθ : θ - θ' ∈ I.mem f g := (Submodule.Quotient.eq _).1 hθ
    have hκ : κ - κ' ∈ I.mem g h := (Submodule.Quotient.eq _).1 hκ
    refine (Submodule.Quotient.eq _).2 ?_
    have h := (I.mem f h).add_mem (I.comp_right hθ κ) (I.comp_left θ' hκ)
    rwa [Preadditive.sub_comp, Preadditive.comp_sub, sub_add_sub_cancel] at h) θ κ

/-- The 1-morphisms of the quotient. -/
def Arr (_ : TwoIdeal B) (x y : B) : Type u := x ⟶ y

instance (x y : B) : Category.{u} (I.Arr x y) where
  Hom f g := I.Hom₂ (x := x) (y := y) f g
  id (f : x ⟶ y) := I.proj (𝟙 f)
  comp := I.comp
  id_comp := by
    rintro f g ⟨θ⟩
    exact congrArg I.proj (Category.id_comp θ)
  comp_id := by
    rintro f g ⟨θ⟩
    exact congrArg I.proj (Category.comp_id θ)
  assoc := by
    rintro f g h l ⟨θ⟩ ⟨κ⟩ ⟨ρ⟩
    exact congrArg I.proj (Category.assoc θ κ ρ)

/-- The functor that takes a 2-morphism to its class. -/
def projection (x y : B) : (x ⟶ y) ⥤ I.Arr x y where
  obj f := f
  map θ := I.proj θ

instance (x y : B) : Preadditive (I.Arr x y) where
  homGroup f g := inferInstanceAs (AddCommGroup (I.Hom₂ (x := x) (y := y) f g))
  add_comp := by
    rintro f g h ⟨θ⟩ ⟨θ'⟩ ⟨κ⟩
    exact congrArg I.proj (Preadditive.add_comp _ _ _ θ θ' κ)
  comp_add := by
    rintro f g h ⟨θ⟩ ⟨κ⟩ ⟨κ'⟩
    exact congrArg I.proj (Preadditive.comp_add _ _ _ θ κ κ')

instance (x y : B) : Linear k (I.Arr x y) where
  homModule f g := inferInstanceAs (Module k (I.Hom₂ (x := x) (y := y) f g))
  smul_comp := by
    rintro f g h c ⟨θ⟩ ⟨κ⟩
    exact congrArg I.proj (Linear.smul_comp _ _ _ c θ κ)
  comp_smul := by
    rintro f g h ⟨θ⟩ c ⟨κ⟩
    exact congrArg I.proj (Linear.comp_smul _ _ _ θ c κ)

instance (x y : B) : (I.projection x y).Additive where
  map_add := rfl

instance (x y : B) : (I.projection x y).Linear k where
  map_smul _ _ := rfl

/-- The whiskering on the left of the quotient. -/
def left (f : x ⟶ y) {g h : y ⟶ z} : I.Hom₂ g h → I.Hom₂ (f ≫ g) (f ≫ h) :=
  Quotient.map (fun θ => f ◁ θ) (fun θ θ' hθ => by
    rw [← Quotient.eq_iff_equiv] at hθ ⊢
    have hθ : θ - θ' ∈ I.mem g h := (Submodule.Quotient.eq _).1 hθ
    let L := AddMonoidHom.mk' (fun t : g ⟶ h => f ◁ t)
      fun _ _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
    exact (Submodule.Quotient.eq _).2 (map_sub L θ θ' ▸ I.whiskerLeft f hθ))

/-- The whiskering on the right of the quotient. -/
def right {f g : x ⟶ y} (θ : I.Hom₂ f g) (h : y ⟶ z) : I.Hom₂ (f ≫ h) (g ≫ h) :=
  Quotient.map (fun θ => θ ▷ h) (fun θ θ' hθ => by
    rw [← Quotient.eq_iff_equiv] at hθ ⊢
    have hθ : θ - θ' ∈ I.mem f g := (Submodule.Quotient.eq _).1 hθ
    let R := AddMonoidHom.mk' (fun t : f ⟶ g => t ▷ h)
      fun _ _ => LocallyLinear.add_whiskerRight (k := k) _ _ _
    exact (Submodule.Quotient.eq _).2 (map_sub R θ θ' ▸ I.whiskerRight hθ h)) θ

/-- Equal 2-morphisms have equal classes. -/
theorem proj_heq {f g f' g' : x ⟶ y} {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : cell θ = cell θ') :
    I.proj θ ≍ I.proj θ' := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := cell_eq_iff.1 h
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rw [eq_of_heq h₃]

/-- The quotient of a linear 2-category by an ideal, on the objects with a property. -/
def core (P : B → Prop) : TwoCatCore.{w, u} k where
  Obj := {x : B // P x}
  Hom x y := I.Arr x.1 y.1
  homFinite x y := ⟨fun (f g : x.1 ⟶ y.1) => by
    have := (B.locallyLinear.homFinite x.1 y.1).1 f g
    exact inferInstanceAs (Module.Finite k ((f ⟶ g) ⧸ I.mem f g))⟩
  one x := 𝟙 x.1
  mul {x y z} (f : x.1 ⟶ y.1) (g : y.1 ⟶ z.1) := f ≫ g
  one_mul := Strict.id_comp
  mul_one := Strict.comp_id
  mul_assoc := Strict.assoc
  left := I.left
  right := I.right
  left_id f g := congrArg I.proj (whiskerLeft_id f g)
  left_comp := by
    rintro x y z f g g' g'' ⟨κ⟩ ⟨κ'⟩
    exact congrArg I.proj (whiskerLeft_comp f κ κ')
  right_id f g := congrArg I.proj (id_whiskerRight f g)
  right_comp := by
    rintro x y z f f' f'' ⟨θ⟩ ⟨θ'⟩ g
    exact congrArg I.proj (comp_whiskerRight θ θ' g)
  left_add := by
    rintro x y z f g g' ⟨κ⟩ ⟨κ'⟩
    exact congrArg I.proj (LocallyLinear.whiskerLeft_add (k := k) f κ κ')
  left_smul := by
    rintro x y z f g g' c ⟨κ⟩
    exact congrArg I.proj (LocallyLinear.whiskerLeft_smul (k := k) f c κ)
  right_add := by
    rintro x y z f f' ⟨θ⟩ ⟨θ'⟩ g
    exact congrArg I.proj (LocallyLinear.add_whiskerRight (k := k) θ θ' g)
  right_smul := by
    rintro x y z f f' c ⟨θ⟩ g
    exact congrArg I.proj (LocallyLinear.smul_whiskerRight (k := k) c θ g)
  exchange := by
    rintro x y z f f' g g' ⟨θ⟩ ⟨κ⟩
    exact congrArg I.proj (whisker_exchange θ κ)
  one_left := by
    rintro x y (f f' : x.1 ⟶ y.1) ⟨θ⟩
    exact I.proj_heq ((cell_whiskerLeft _ _).trans (arr_id_horiz _))
  right_one := by
    rintro x y (f f' : x.1 ⟶ y.1) ⟨θ⟩
    exact I.proj_heq ((cell_whiskerRight _ _).trans (horiz_arr_id _))
  mul_left := by
    rintro x y z t (f : x.1 ⟶ y.1) (g : y.1 ⟶ z.1) (h h' : z.1 ⟶ t.1) ⟨κ⟩
    exact I.proj_heq (cell_comp_whiskerLeft f g κ)
  right_mul := by
    rintro x y z t (f f' : x.1 ⟶ y.1) ⟨θ⟩ (g : y.1 ⟶ z.1) (h : z.1 ⟶ t.1)
    exact I.proj_heq (cell_whiskerRight_comp θ g h)
  left_right := by
    rintro x y z t (f : x.1 ⟶ y.1) (g g' : y.1 ⟶ z.1) ⟨κ⟩ (h : z.1 ⟶ t.1)
    exact I.proj_heq (cell_whisker_assoc f κ h)

/-- The quotient 2-category. -/
abbrev quotient (P : B → Prop) : LinearTwoCat.{w, u} k := (I.core P).toTwoCat

/-- A 1-morphism of the quotient. -/
abbrev of {P : B → Prop} {x y : I.quotient P} (f : x.1 ⟶ y.1) : x ⟶ y := f

/-- The class of a 2-morphism, as a 2-morphism of the quotient. -/
def cls {P : B → Prop} {x y : I.quotient P} {f g : x.1 ⟶ y.1} (θ : f ⟶ g) :
    I.of (x := x) (y := y) f ⟶ I.of g :=
  I.proj θ

/-- Equal 2-morphisms have equal classes. -/
theorem cell_cls {P : B → Prop} {x y x' y' : I.quotient P} {f g : x.1 ⟶ y.1} {f' g' : x'.1 ⟶ y'.1}
    {θ : f ⟶ g} {θ' : f' ⟶ g'} (h : cell θ = cell θ') :
    cell (I.cls (x := x) (y := y) θ) = cell (I.cls (x := x') (y := y') θ') := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨x', hx'⟩ := x'
  obtain ⟨y', hy'⟩ := y'
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cell_eq_iff.1 h
  obtain rfl : x = x' := h₁
  obtain rfl : y = y' := h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  rw [eq_of_heq h₅]

section

variable {I} {C : LinearTwoCat.{w, u} k} {J : TwoIdeal C} {P : B → Prop} {Q : C → Prop} {φ : B → C}
  (F : LinearTwoFun B C φ) (hP : ∀ x, P x → Q (φ x))
  (hI : ∀ {x y : B} {f g : x ⟶ y} {θ : f ⟶ g}, P x → P y → θ ∈ I.mem f g →
    (F.map x y).map θ ∈ J.mem _ _)

/-- A map of objects on the objects of the quotients. -/
def mapObj (x : I.quotient P) : J.quotient Q := ⟨φ x.1, hP x.1 x.2⟩

include hI in
/-- A strict 2-functor on the 2-morphisms of the quotients. -/
def map₂ {x y : B} (hx : P x) (hy : P y) {f g : x ⟶ y} :
    I.Hom₂ f g → J.Hom₂ ((F.map x y).obj f) ((F.map x y).obj g) :=
  Quotient.map (fun θ => (F.map x y).map θ) (fun θ θ' hθ => by
    rw [← Quotient.eq_iff_equiv] at hθ ⊢
    have hθ : θ - θ' ∈ I.mem f g := (Submodule.Quotient.eq _).1 hθ
    have := (F.linear x y).1
    exact (Submodule.Quotient.eq _).2 ((F.map x y).map_sub ▸ hI hx hy hθ))

/-- The strict 2-functor of the quotients given by one that respects the ideals. -/
def quotientFun : LinearTwoFun (I.quotient P) (J.quotient Q) (mapObj hP) :=
  mkTwoFun (mapObj hP)
    (fun x y =>
      { obj := fun f => (F.map x.1 y.1).obj f
        map := map₂ F hI x.2 y.2
        map_id := fun f => congrArg J.proj ((F.map x.1 y.1).map_id f)
        map_comp := by
          rintro f g h ⟨θ⟩ ⟨κ⟩
          exact congrArg J.proj ((F.map x.1 y.1).map_comp θ κ) })
    (fun x y => by
      have := (F.linear x.1 y.1).1
      have := (F.linear x.1 y.1).2
      refine ⟨⟨?_⟩, ⟨?_⟩⟩
      · rintro f g ⟨θ⟩ ⟨κ⟩
        exact congrArg J.proj ((F.map x.1 y.1).map_add)
      · rintro f g ⟨θ⟩ c
        exact congrArg J.proj ((F.map x.1 y.1).map_smul c θ))
    (fun x => F.map_id x.1) (fun p q => F.map_comp p q)
    (by
      rintro x y z (p : x.1 ⟶ y.1) (q q' : y.1 ⟶ z.1) ⟨θ⟩
      exact J.proj_heq ((congrArg cell (F.map_whiskerLeft p θ)).trans
        ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _))))
    (by
      rintro x y z (p p' : x.1 ⟶ y.1) ⟨θ⟩ (q : y.1 ⟶ z.1)
      exact J.proj_heq ((congrArg cell (F.map_whiskerRight θ q)).trans
        ((cell_eqToHom_comp _ _).trans (cell_comp_eqToHom _ _))))

end

end TwoIdeal

/-- A part of a linear Gray category: some of its objects, on which 2-morphisms in an ideal are
to be zero. -/
structure GrayPart {ι₀ : Type} (D : LinearGrayCat.{w, u} k ι₀) {ι : Type} (s : ι → ι₀) where
  /-- The objects. -/
  obj {i j : ι} (x : D.hom (s i) (s j)) : Prop
  /-- The ideals. -/
  ideal (i j : ι) : TwoIdeal (D.hom (s i) (s j))
  /-- The units belong to the objects. -/
  unit (i : ι) : obj (i := i) (j := i) (D.unit (s i))
  /-- Tensor products belong to the objects. -/
  tensor {i j l : ι} {x : D.hom (s i) (s j)} {y : D.hom (s j) (s l)} (hx : obj x) (hy : obj y) :
    obj (i := i) (j := l) (D.tensor x y)
  /-- Tensoring on the left with an object preserves the ideals. -/
  left {i j l : ι} {a : D.hom (s i) (s j)} (ha : obj a) {x y : D.hom (s j) (s l)} {f g : x ⟶ y}
    {θ : f ⟶ g} (hθ : θ ∈ (ideal j l).mem f g) :
    ((D.left a).map x y).map θ ∈ (ideal i l).mem _ _
  /-- Tensoring on the right with an object preserves the ideals. -/
  right {i j l : ι} {b : D.hom (s j) (s l)} (hb : obj b) {x y : D.hom (s i) (s j)} {f g : x ⟶ y}
    {θ : f ⟶ g} (hθ : θ ∈ (ideal i j).mem f g) :
    ((D.right b).map x y).map θ ∈ (ideal i l).mem _ _

namespace GrayPart

variable {ι₀ ι : Type} {D : LinearGrayCat.{w, u} k ι₀} {s : ι → ι₀} (R : GrayPart D s)

/-- The 2-categories of morphisms. -/
abbrev hom (i j : ι) : LinearTwoCat.{w, u} k := (R.ideal i j).quotient R.obj

/-- The class of an invertible 2-morphism. -/
def clsIso {i j : ι} {x y : R.hom i j} {f g : x.1 ⟶ y.1} (e : f ≅ g) :
    (R.ideal i j).of (x := x) (y := y) f ≅ (R.ideal i j).of g where
  hom := (R.ideal i j).cls e.hom
  inv := (R.ideal i j).cls e.inv
  hom_inv_id := congrArg (R.ideal i j).proj e.hom_inv_id
  inv_hom_id := congrArg (R.ideal i j).proj e.inv_hom_id

/-- The linear Gray category. -/
def toGrayCat : LinearGrayCat.{w, u} k ι where
  hom := R.hom
  unit i := ⟨D.unit (s i), R.unit i⟩
  tensor x y := ⟨D.tensor x.1 y.1, R.tensor x.2 y.2⟩
  tensor_assoc a b c := Subtype.ext (D.tensor_assoc a.1 b.1 c.1)
  unit_tensor a := Subtype.ext (D.unit_tensor a.1)
  tensor_unit a := Subtype.ext (D.tensor_unit a.1)
  left a := TwoIdeal.quotientFun (D.left a.1) (fun _ => R.tensor a.2) fun _ _ => R.left a.2
  right b := TwoIdeal.quotientFun (D.right b.1) (fun _ hx => R.tensor hx b.2)
    fun _ _ => R.right b.2
  left_unit x y := heq_functor (Subtype.ext (D.unit_tensor x.1)) (Subtype.ext (D.unit_tensor y.1))
    (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_functor (D.unit_tensor x.1) (D.unit_tensor y.1)
        (D.left_unit x.1 y.1) θ))
  right_unit x y := heq_functor (Subtype.ext (D.tensor_unit x.1)) (Subtype.ext (D.tensor_unit y.1))
    (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_functor (D.tensor_unit x.1) (D.tensor_unit y.1)
        (D.right_unit x.1 y.1) θ))
  left_tensor a b x y := heq_functor (Subtype.ext (D.tensor_assoc a.1 b.1 x.1).symm)
    (Subtype.ext (D.tensor_assoc a.1 b.1 y.1).symm) (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_left_tensor D a.1 b.1 θ))
  right_tensor a b x y := heq_functor (Subtype.ext (D.tensor_assoc x.1 a.1 b.1))
    (Subtype.ext (D.tensor_assoc y.1 a.1 b.1)) (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_right_tensor D a.1 b.1 θ))
  left_right a b x y := heq_functor (Subtype.ext (D.tensor_assoc a.1 x.1 b.1).symm)
    (Subtype.ext (D.tensor_assoc a.1 y.1 b.1).symm) (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_left_right D a.1 b.1 θ))
  interchange f g := R.clsIso (D.interchange f g)
  interchange_natural_left := by
    rintro i j l a a' b b' f f' ⟨η⟩ g
    exact congrArg (R.ideal i l).proj (D.interchange_natural_left η g)
  interchange_natural_right := by
    rintro i j l a a' b b' f g g' ⟨θ⟩
    exact congrArg (R.ideal i l).proj (D.interchange_natural_right f θ)
  interchange_comp_left {i j l a a' a'' b b'} f f' g := by
    have h := congrArg ((R.ideal i l).projection _ _).map (D.interchange_comp_left f f' g)
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Functor.map_comp,
      eqToHom_map] at h
    exact h
  interchange_comp_right {i j l a a' b b' b''} f g g' := by
    have h := congrArg ((R.ideal i l).projection _ _).map (D.interchange_comp_right f g g')
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Functor.map_comp,
      eqToHom_map] at h
    exact h
  left_interchange {_ _ _ _} c {a a' b b'} f g :=
    (cell_eq_iff.1 (TwoIdeal.cell_cls _ (x := ⟨_, R.tensor c.2 (R.tensor a.2 b.2)⟩)
      (y := ⟨_, R.tensor c.2 (R.tensor a'.2 b'.2)⟩) (x' := ⟨_, R.tensor (R.tensor c.2 a.2) b.2⟩)
      (y' := ⟨_, R.tensor (R.tensor c.2 a'.2) b'.2⟩)
      (cell_left_interchange D c.1 f g))).2.2.2.2
  right_interchange {_ _ _ _} c {a a' b b'} f g :=
    (cell_eq_iff.1 (TwoIdeal.cell_cls _ (x := ⟨_, R.tensor (R.tensor a.2 b.2) c.2⟩)
      (y := ⟨_, R.tensor (R.tensor a'.2 b'.2) c.2⟩) (x' := ⟨_, R.tensor a.2 (R.tensor b.2 c.2)⟩)
      (y' := ⟨_, R.tensor a'.2 (R.tensor b'.2 c.2)⟩)
      (cell_right_interchange D c.1 f g))).2.2.2.2
  middle_interchange {_ _ _ _} c {a a' b b'} f g :=
    (cell_eq_iff.1 (TwoIdeal.cell_cls _ (x := ⟨_, R.tensor (R.tensor a.2 c.2) b.2⟩)
      (y := ⟨_, R.tensor (R.tensor a'.2 c.2) b'.2⟩) (x' := ⟨_, R.tensor a.2 (R.tensor c.2 b.2)⟩)
      (y' := ⟨_, R.tensor a'.2 (R.tensor c.2 b'.2)⟩)
      (cell_middle_interchange D c.1 f g))).2.2.2.2

section

variable {R} {D' : LinearGrayCat.{w, u} k ι₀} {R' : GrayPart D' s} (Φ : D ⟶ D')
  (hobj : ∀ {i j : ι} (x : D.hom (s i) (s j)), R.obj x → R'.obj (Φ.obj _ _ x))
  (hideal : ∀ {i j : ι} {x y : D.hom (s i) (s j)} {f g : x ⟶ y} {θ : f ⟶ g}, R.obj x → R.obj y →
    θ ∈ (R.ideal i j).mem f g → ((Φ.fn _ _).map x y).map θ ∈ (R'.ideal i j).mem _ _)

/-- The strict functor of the parts given by one that respects them. -/
def map : R.toGrayCat ⟶ R'.toGrayCat where
  obj i j := TwoIdeal.mapObj (φ := Φ.obj (s i) (s j)) hobj
  fn i j := TwoIdeal.quotientFun (Φ.fn (s i) (s j)) hobj hideal
  obj_unit i := Subtype.ext (Φ.obj_unit (s i))
  obj_tensor a b := Subtype.ext (Φ.obj_tensor a.1 b.1)
  fn_left a x y := heq_functor (Subtype.ext (Φ.obj_tensor a.1 x.1))
    (Subtype.ext (Φ.obj_tensor a.1 y.1)) (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_functor (Φ.obj_tensor a.1 x.1) (Φ.obj_tensor a.1 y.1)
        (Φ.fn_left a.1 x.1 y.1) θ))
  fn_right b x y := heq_functor (Subtype.ext (Φ.obj_tensor x.1 b.1))
    (Subtype.ext (Φ.obj_tensor y.1 b.1)) (by
      rintro f g ⟨θ⟩
      exact TwoIdeal.cell_cls _ (cell_functor (Φ.obj_tensor x.1 b.1) (Φ.obj_tensor y.1 b.1)
        (Φ.fn_right b.1 x.1 y.1) θ))
  fn_interchange {_ _ _ a a' b b'} p q :=
    (cell_eq_iff.1 (TwoIdeal.cell_cls _ (x := ⟨_, hobj _ (R.tensor a.2 b.2)⟩)
      (y := ⟨_, hobj _ (R.tensor a'.2 b'.2)⟩) (x' := ⟨_, R'.tensor (hobj _ a.2) (hobj _ b.2)⟩)
      (y' := ⟨_, R'.tensor (hobj _ a'.2) (hobj _ b'.2)⟩) (cell_fn_interchange Φ p q))).2.2.2.2

end

end GrayPart

end FurtherProofs.GrayCategories
