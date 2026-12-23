/-
Morphisms of a braided monoidal category with an open end that strands pass freely.
-/
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Morphisms with an open end

Let `r : P ⟶ P` be an endomorphism in a preadditive braided monoidal category.  A *morphism from
`X` to `Y` with an open end* at `r` is a morphism `X ⊗ P ⟶ Y`, where two of them are identified when
they agree behind `r`.  If `r` is *transparent*, that is, if every strand passes freely round the
bundle `P` in front of `r`, it does not matter on which side of the other strands the open end is
led to the bottom.  Two open ends, at `r : P ⟶ P` and `s : Q ⟶ Q`, can be joined by a copairing
`c : 𝟙_ C ⟶ P ⊗ Q` that carries `r` over to `s`.

## Main definitions

* `FurtherNotions.KirbyPlug.Open r X Y`: morphisms from `X` to `Y` with an open end at `r`.
* `FurtherNotions.KirbyPlug.Open.comp`, `pre`, `left`, `right`: composition with morphisms on both
  sides, and strands added on the left and on the right.
* `FurtherNotions.KirbyPlug.Open.pair`: two open ends joined.
* `FurtherNotions.KirbyPlug.IsTransparent r`: strands pass freely round `r`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Raw

variable {P Q X Y Z W : C}

/-- The strand `Z` added on the left of a morphism `X ⊗ P ⟶ Y`. -/
def rawLeft (Z : C) (f : X ⊗ P ⟶ Y) : (Z ⊗ X) ⊗ P ⟶ Z ⊗ Y :=
  (α_ Z X P).hom ≫ Z ◁ f

/-- Two morphisms `f : X ⊗ P ⟶ Y` and `g : Y ⊗ Q ⟶ Z`, one after the other, with the ends `P` and
`Q` joined by `c`. -/
def rawPair (c : 𝟙_ C ⟶ P ⊗ Q) (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) : X ⟶ Z :=
  (ρ_ X).inv ≫ X ◁ c ≫ (α_ X P Q).inv ≫ f ▷ Q ≫ g

variable (c : 𝟙_ C ⟶ P ⊗ Q)

/-- A morphism behind two morphisms whose ends are joined. -/
theorem rawPair_comp (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) (h : Z ⟶ W) :
    rawPair c f (g ≫ h) = rawPair c f g ≫ h := by
  simp [rawPair]

/-- A morphism between two morphisms whose ends are joined may belong to either of them. -/
theorem rawPair_whiskerRight_comp (f : X ⊗ P ⟶ Y) (h : Y ⟶ Z) (g : Z ⊗ Q ⟶ W) :
    rawPair c f (h ▷ Q ≫ g) = rawPair c (f ≫ h) g := by
  simp [rawPair]

/-- A morphism in front of two morphisms whose ends are joined. -/
theorem rawPair_comp_left (h : W ⟶ X) (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    rawPair c (h ▷ P ≫ f) g = h ≫ rawPair c f g := by
  simp only [rawPair, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- Strands on the left of both morphisms are strands on the left of the joined ones. -/
theorem rawPair_rawLeft (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    rawPair c (rawLeft W f) (rawLeft W g) = W ◁ rawPair c f g := by
  simp [rawPair, rawLeft]

variable [BraidedCategory C]

/-- The strand `Z` added on the right of a morphism `X ⊗ P ⟶ Y`; the end `P` is led past it. -/
def rawRight (f : X ⊗ P ⟶ Y) (Z : C) : (X ⊗ Z) ⊗ P ⟶ Y ⊗ Z :=
  (α_ X Z P).hom ≫ X ◁ (β_ Z P).hom ≫ (α_ X P Z).inv ≫ f ▷ Z

/-- A morphism in front, with strands on the right. -/
theorem rawRight_comp_left (h : W ⟶ X) (f : X ⊗ P ⟶ Y) :
    rawRight (h ▷ P ≫ f) Z = (h ▷ Z) ▷ P ≫ rawRight f Z := by
  simp only [rawRight, comp_whiskerRight]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc]

/-- A morphism of the strands on the right may pass the morphism with an end. -/
theorem rawRight_exchange (f : X ⊗ P ⟶ Y) (g : Z ⟶ W) :
    rawRight f Z ≫ Y ◁ g = (X ◁ g) ▷ P ≫ rawRight f W := by
  simp only [rawRight, Category.assoc]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_left, whiskerLeft_comp_assoc,
    associator_naturality_middle_assoc]

/-- Strands on the right of both morphisms are strands on the right of the joined ones. -/
theorem rawPair_rawRight (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    rawPair c (rawRight f W) (rawRight g W) = rawPair c f g ▷ W := by
  have h := congrArg (fun t => (ρ_ (X ⊗ W)).inv ≫ (α_ X W (𝟙_ C)).hom ≫ X ◁ t ≫ (α_ X _ W).inv ≫
    (α_ X P Q).inv ▷ W ≫ f ▷ Q ▷ W ≫ g ▷ W) (BraidedCategory.braiding_naturality_right W c)
  simp only [rawPair, rawRight, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simpa using h

variable {c} in
/-- Two morphisms side by side may be joined in either order. -/
theorem rawPair_exchange {c' : 𝟙_ C ⟶ Q ⊗ P} (h : c' ≫ (β_ Q P).hom = c) {X' Y' : C}
    (f : X ⊗ P ⟶ Y) (g : X' ⊗ Q ⟶ Y') :
    rawPair c' (rawLeft X g) (rawRight f Y') = rawPair c (rawRight f X') (rawLeft Y g) := by
  subst h
  simp only [rawPair, rawRight, rawLeft, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    BraidedCategory.braiding_naturality_left, associator_naturality_left_assoc,
    ← whisker_exchange]
  simp

/-- An endomorphism `r` of a bundle `P` is **transparent** when every strand passes freely round the
bundle next to `r`. -/
def IsTransparent (r : P ⟶ P) : Prop :=
  ∀ Z : C, r ▷ Z ≫ (β_ P Z).hom ≫ (β_ Z P).hom = r ▷ Z

variable {r : P ⟶ P}

/-- Behind a transparent endomorphism strands on the left may be led once round the end. -/
theorem IsTransparent.whiskerLeft_braiding (h : IsTransparent r) (Z : C) :
    Z ◁ r ≫ (β_ Z P).hom ≫ (β_ P Z).hom = Z ◁ r := by
  have e : r ▷ Z ≫ (β_ P Z).hom = r ▷ Z ≫ (β_ Z P).inv := by
    rw [← cancel_mono (β_ Z P).hom, Category.assoc, h]
    simp
  rw [BraidedCategory.braiding_naturality_right_assoc, e]
  simp

/-- The braiding moves strands from the right to the left of a morphism with a transparent end. -/
theorem IsTransparent.rawRight_braiding (h : IsTransparent r) (f : X ⊗ P ⟶ Y) (Z : C) :
    (X ⊗ Z) ◁ r ≫ rawRight f Z ≫ (β_ Y Z).hom =
      (X ⊗ Z) ◁ r ≫ (β_ X Z).hom ▷ P ≫ rawLeft Z f := by
  have e := congrArg (fun t => X ◁ t ≫ (α_ X Z P).inv ≫ (β_ X Z).hom ▷ P ≫ (α_ Z X P).hom ≫ Z ◁ f)
    (h.whiskerLeft_braiding Z)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e
  simp only [rawRight, rawLeft, tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc,
    BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom,
    Iso.inv_hom_id_assoc]
  rw [e]

/-- The braiding moves strands from the left to the right of a morphism with an end. -/
theorem rawLeft_braiding (f : X ⊗ P ⟶ Y) (Z : C) :
    rawLeft Z f ≫ (β_ Z Y).hom = (β_ Z X).hom ▷ P ≫ rawRight f Z := by
  simp [rawRight, rawLeft]

/-- The twist may pass a morphism whose end is transparent and absorbs the twist. -/
theorem IsTransparent.comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (h : IsTransparent r)
    (h' : r ≫ θ.hom.app P = r) (f : X ⊗ P ⟶ Y) :
    X ◁ r ≫ f ≫ θ.hom.app Y = X ◁ r ≫ θ.hom.app X ▷ P ≫ f := by
  have e := θ.hom.naturality f
  simp only [Functor.id_map, Functor.id_obj] at e
  rw [e, hθ, MonoidalCategory.tensorHom_def']
  have e1 := h.whiskerLeft_braiding X
  simp only [Category.assoc]
  rw [reassoc_of% e1, ← whiskerLeft_comp_assoc, h']
  rfl

end Raw

section Quotient

variable [Preadditive C] {P Q : C}

/-- The morphisms `X ⊗ P ⟶ Y` that vanish behind `r : P ⟶ P`. -/
def nullEnds (r : P ⟶ P) (X Y : C) : AddSubgroup (X ⊗ P ⟶ Y) :=
  (Preadditive.leftComp Y (X ◁ r)).ker

/-- **Morphisms from `X` to `Y` with an open end** at `r : P ⟶ P`: morphisms `X ⊗ P ⟶ Y`, up to
those that vanish behind `r`. -/
abbrev Open (r : P ⟶ P) (X Y : C) : Type v :=
  (X ⊗ P ⟶ Y) ⧸ nullEnds r X Y

namespace Open

variable {r : P ⟶ P} {s : Q ⟶ Q} {W X Y Z : C}

/-- The morphism with an open end given by a morphism `X ⊗ P ⟶ Y`. -/
def mk (r : P ⟶ P) (f : X ⊗ P ⟶ Y) : Open r X Y := QuotientAddGroup.mk f

/-- Every morphism with an open end is given by a morphism with an end. -/
theorem mk_surjective (x : Open r X Y) : ∃ f, mk r f = x := QuotientAddGroup.mk_surjective x

/-- Two morphisms with an end give the same one if and only if they agree behind `r`. -/
theorem mk_eq_mk {f g : X ⊗ P ⟶ Y} : mk r f = mk r g ↔ X ◁ r ≫ f = X ◁ r ≫ g := by
  rw [mk, mk, QuotientAddGroup.eq, nullEnds, AddMonoidHom.mem_ker, map_add, map_neg,
    neg_add_eq_zero]
  rfl

/-- The morphism with an open end is additive in the morphism that gives it. -/
@[simp] theorem mk_add (f g : X ⊗ P ⟶ Y) : mk r (f + g) = mk r f + mk r g := rfl

/-- An additive map between morphisms with the end `P` that respects vanishing behind `r`, on
morphisms with an open end. -/
def map {X' Y' : C} (φ : (X ⊗ P ⟶ Y) →+ (X' ⊗ P ⟶ Y'))
    (h : ∀ f, X ◁ r ≫ f = 0 → X' ◁ r ≫ φ f = 0) : Open r X Y →+ Open r X' Y' :=
  QuotientAddGroup.map _ _ φ h

/-- A morphism with an open end, followed by a morphism. -/
def comp (x : Open r X Y) (g : Y ⟶ Z) : Open r X Z :=
  map (Preadditive.rightComp _ g) (fun f hf => by
    change X ◁ r ≫ f ≫ g = 0
    rw [reassoc_of% hf, Limits.zero_comp]) x

/-- A morphism behind a given morphism with an open end. -/
@[simp] theorem mk_comp (f : X ⊗ P ⟶ Y) (g : Y ⟶ Z) : (mk r f).comp g = mk r (f ≫ g) := rfl

/-- A morphism with an open end, after a morphism. -/
def pre (f : X ⟶ Y) (x : Open r Y Z) : Open r X Z :=
  map (Preadditive.leftComp _ (f ▷ P)) (fun g hg => by
    change X ◁ r ≫ f ▷ _ ≫ g = 0
    rw [whisker_exchange_assoc, hg, Limits.comp_zero]) x

/-- A morphism in front of a given morphism with an open end. -/
@[simp] theorem pre_mk (f : X ⟶ Y) (g : Y ⊗ P ⟶ Z) : pre f (mk r g) = mk r (f ▷ P ≫ g) := rfl

/-- Composition with a morphism behind is additive in the morphism with an open end. -/
@[simp] theorem add_comp (x y : Open r X Y) (g : Y ⟶ Z) : (x + y).comp g = x.comp g + y.comp g :=
  map_add _ x y

/-- The composite of `0` with a morphism behind it is `0`. -/
@[simp] theorem zero_comp (g : Y ⟶ Z) : (0 : Open r X Y).comp g = 0 := map_zero _

/-- Composition with a morphism in front is additive in the morphism with an open end. -/
@[simp] theorem pre_add (f : X ⟶ Y) (x y : Open r Y Z) : pre f (x + y) = pre f x + pre f y :=
  map_add _ x y

/-- The composite of a morphism in front with `0` is `0`. -/
@[simp] theorem pre_zero (f : X ⟶ Y) : pre f (0 : Open r Y Z) = 0 := map_zero _

/-- Composition with a morphism behind is additive in this morphism. -/
@[simp] theorem comp_add (x : Open r X Y) (g h : Y ⟶ Z) : x.comp (g + h) = x.comp g + x.comp h := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  simp

/-- Composition with an identity behind changes nothing. -/
@[simp] theorem comp_id (x : Open r X Y) : x.comp (𝟙 Y) = x := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  simp

/-- Composition with an identity in front changes nothing. -/
@[simp] theorem id_pre (x : Open r X Y) : pre (𝟙 X) x = x := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  simp

/-- Two morphisms behind may be composed first. -/
@[simp] theorem comp_comp (x : Open r W X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (x.comp f).comp g = x.comp (f ≫ g) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp

/-- Two morphisms in front may be composed first. -/
@[simp] theorem pre_pre (f : W ⟶ X) (g : X ⟶ Y) (x : Open r Y Z) :
    pre f (pre g x) = pre (f ≫ g) x := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp

/-- Composition in front and composition behind commute. -/
@[simp] theorem pre_comp (f : W ⟶ X) (x : Open r X Y) (g : Y ⟶ Z) :
    (pre f x).comp g = pre f (x.comp g) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp

variable [MonoidalPreadditive C]

/-- A morphism with an open end, with a strand added on its left. -/
def left (Z : C) (x : Open r X Y) : Open r (Z ⊗ X) (Z ⊗ Y) :=
  map { toFun := rawLeft Z
        map_zero' := by simp [rawLeft]
        map_add' := by simp [rawLeft] } (fun f hf => by
    change (Z ⊗ X) ◁ r ≫ rawLeft Z f = 0
    have e := congrArg (fun t => (α_ Z X _).hom ≫ Z ◁ t) hf
    simpa [rawLeft] using e) x

/-- Strands on the left of a given morphism with an open end. -/
@[simp] theorem left_mk (Z : C) (f : X ⊗ P ⟶ Y) : left Z (mk r f) = mk r (rawLeft Z f) := rfl

/-- Composition with a morphism in front is additive in this morphism. -/
@[simp] theorem add_pre (f g : X ⟶ Y) (x : Open r Y Z) : pre (f + g) x = pre f x + pre g x := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp

/-- Strands on the left are additive in the morphism with an open end. -/
@[simp] theorem left_add (Z : C) (x y : Open r X Y) : left Z (x + y) = left Z x + left Z y :=
  map_add _ x y

/-- Strands on the left of `0` give `0`. -/
@[simp] theorem left_zero (Z : C) : left Z (0 : Open r X Y) = 0 := map_zero _

/-- Strands on the left of a composite with a morphism behind. -/
@[simp] theorem left_comp (Z : C) (x : Open r W X) (g : X ⟶ Y) :
    left Z (x.comp g) = (left Z x).comp (Z ◁ g) := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  simp [rawLeft]

/-- Strands on the left of a composite with a morphism in front. -/
@[simp] theorem left_pre (Z : C) (f : W ⟶ X) (x : Open r X Y) :
    left Z (pre f x) = pre (Z ◁ f) (left Z x) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawLeft]

/-- A morphism of the strands on the left may pass the morphism with an open end. -/
theorem left_exchange (f : W ⟶ X) (x : Open r Y Z) :
    (left W x).comp (f ▷ Z) = pre (f ▷ Y) (left X x) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawLeft, whisker_exchange]

/-- Two bundles of strands on the left may be put there one after the other. -/
theorem left_left (x : Open r X Y) :
    (x.left (W ⊗ Z)).comp (α_ W Z Y).hom = pre (α_ W Z X).hom ((x.left Z).left W) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawLeft]

/-- The unit object on the left changes nothing. -/
theorem left_unit (x : Open r X Y) : (x.left (𝟙_ C)).comp (λ_ Y).hom = pre (λ_ X).hom x := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawLeft]

/-- A copairing `c` **carries** `r` to `s` when it makes no difference whether `r` is put on its
first end or `s` on its second. -/
def Carries (c : 𝟙_ C ⟶ P ⊗ Q) (r : P ⟶ P) (s : Q ⟶ Q) : Prop :=
  c ≫ r ▷ Q = c ≫ P ◁ s

variable {c : 𝟙_ C ⟶ P ⊗ Q}

/-- Two morphisms with open ends at `r` and `s`, one after the other, the ends being joined by a
copairing that carries `r` to `s`. -/
def pairHom (h : Carries c r s) : Open r X Y →+ Open s Y Z →+ (X ⟶ Z) :=
  QuotientAddGroup.lift _
    { toFun := fun f => QuotientAddGroup.lift _
        { toFun := fun g => rawPair (c ≫ r ▷ Q) f g
          map_zero' := by simp [rawPair]
          map_add' := by simp [rawPair] } fun g hg => by
            change Y ◁ s ≫ g = 0 at hg
            change rawPair (c ≫ r ▷ Q) f g = 0
            rw [h]
            simp only [rawPair, MonoidalCategory.whiskerLeft_comp, Category.assoc]
            rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, hg]
            simp
      map_zero' := by ext g; simp [rawPair]
      map_add' := fun f f' => by ext g; simp [rawPair] } fun f hf => by
        ext g
        change X ◁ r ≫ f = 0 at hf
        change rawPair (c ≫ r ▷ Q) f g = 0
        simp only [rawPair, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hf]
        simp

/-- Two morphisms with open ends at `r` and `s`, one after the other, the ends being joined by a
copairing that carries `r` to `s`. -/
def pair (h : Carries c r s) (x : Open r X Y) (y : Open s Y Z) : X ⟶ Z := pairHom h x y

variable (h : Carries c r s)

/-- The pairing joins the ends of two given morphisms by the copairing. -/
@[simp] theorem pair_mk (f : X ⊗ P ⟶ Y) (g : Y ⊗ Q ⟶ Z) :
    pair h (mk r f) (mk s g) = rawPair (c ≫ r ▷ Q) f g := rfl

/-- The pairing is additive in the second morphism. -/
@[simp] theorem pair_add (x : Open r X Y) (y y' : Open s Y Z) :
    pair h x (y + y') = pair h x y + pair h x y' := map_add _ y y'

/-- The pairing is additive in the first morphism. -/
@[simp] theorem add_pair (x x' : Open r X Y) (y : Open s Y Z) :
    pair h (x + x') y = pair h x y + pair h x' y := by simp [pair]

/-- The pairing with `0` on the right is `0`. -/
@[simp] theorem pair_zero (x : Open r X Y) : pair h x (0 : Open s Y Z) = 0 := map_zero _

/-- The pairing with `0` on the left is `0`. -/
@[simp] theorem zero_pair (y : Open s Y Z) : pair h (0 : Open r X Y) y = 0 := by simp [pair]

/-- A morphism behind the second one is composed with the pairing. -/
@[simp] theorem pair_comp (x : Open r W X) (y : Open s X Y) (g : Y ⟶ Z) :
    pair h x (y.comp g) = pair h x y ≫ g := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  obtain ⟨k, rfl⟩ := y.mk_surjective
  simp [rawPair_comp]

/-- A morphism between the two may belong to either of them. -/
@[simp] theorem pair_pre (x : Open r W X) (g : X ⟶ Y) (y : Open s Y Z) :
    pair h x (pre g y) = pair h (x.comp g) y := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  obtain ⟨k, rfl⟩ := y.mk_surjective
  simp [rawPair_whiskerRight_comp]

/-- A morphism in front of the first one is composed with the pairing. -/
@[simp] theorem pre_pair (g : W ⟶ X) (x : Open r X Y) (y : Open s Y Z) :
    pair h (pre g x) y = g ≫ pair h x y := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  obtain ⟨k, rfl⟩ := y.mk_surjective
  simp [rawPair_comp_left]

/-- Strands on the left of both morphisms are strands on the left of their pairing. -/
@[simp] theorem pair_left (W : C) (x : Open r X Y) (y : Open s Y Z) :
    pair h (left W x) (left W y) = W ◁ pair h x y := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  obtain ⟨k, rfl⟩ := y.mk_surjective
  simp [rawPair_rawLeft]

variable [BraidedCategory C]

/-- A morphism with an open end, with a strand added on its right. -/
def right (x : Open r X Y) (Z : C) : Open r (X ⊗ Z) (Y ⊗ Z) :=
  map { toFun := fun f => rawRight f Z
        map_zero' := by simp [rawRight]
        map_add' := by simp [rawRight] } (fun f hf => by
    change (X ⊗ Z) ◁ r ≫ rawRight f Z = 0
    have e := congrArg (fun t => (α_ X Z _).hom ≫ X ◁ (β_ Z _).hom ≫ (α_ X _ Z).inv ≫ t ▷ Z) hf
    simp only [rawRight, tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right]
    simpa using e) x

/-- Strands on the right of a given morphism with an open end. -/
@[simp] theorem mk_right (f : X ⊗ P ⟶ Y) (Z : C) : (mk r f).right Z = mk r (rawRight f Z) := rfl

/-- Strands on the right are additive in the morphism with an open end. -/
@[simp] theorem add_right (x y : Open r X Y) (Z : C) : (x + y).right Z = x.right Z + y.right Z :=
  map_add _ x y

/-- Strands on the right of `0` give `0`. -/
@[simp] theorem zero_right (Z : C) : (0 : Open r X Y).right Z = 0 := map_zero _

/-- Strands on the right of a composite with a morphism behind. -/
@[simp] theorem comp_right (x : Open r W X) (g : X ⟶ Y) (Z : C) :
    (x.comp g).right Z = (x.right Z).comp (g ▷ Z) := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  simp [rawRight]

/-- Strands on the right of a composite with a morphism in front. -/
@[simp] theorem pre_right (f : W ⟶ X) (x : Open r X Y) (Z : C) :
    (pre f x).right Z = pre (f ▷ Z) (x.right Z) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawRight_comp_left]

/-- A morphism of the strands on the right may pass the morphism with an open end. -/
theorem right_exchange (x : Open r X Y) (g : W ⟶ Z) :
    (x.right W).comp (Y ◁ g) = pre (X ◁ g) (x.right Z) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawRight_exchange]

/-- Two morphisms with open ends side by side may be paired in either order. -/
theorem pair_exchange {c' : 𝟙_ C ⟶ Q ⊗ P} (h' : Carries c' s r)
    (e : (c' ≫ s ▷ P) ≫ (β_ Q P).hom = c ≫ r ▷ Q) (x : Open r W X) (y : Open s Y Z) :
    pair h' (left W y) (x.right Z) = pair h (x.right Y) (left X y) := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  obtain ⟨k, rfl⟩ := y.mk_surjective
  simp only [left_mk, mk_right, pair_mk]
  exact rawPair_exchange e f k

/-- Strands on the right of both morphisms are strands on the right of their pairing. -/
@[simp] theorem pair_right (x : Open r X Y) (y : Open s Y Z) (W : C) :
    pair h (x.right W) (y.right W) = pair h x y ▷ W := by
  obtain ⟨f, rfl⟩ := x.mk_surjective
  obtain ⟨k, rfl⟩ := y.mk_surjective
  simp [rawPair_rawRight]

/-- Two bundles of strands on the right may be put there one after the other. -/
theorem right_right (x : Open r X Y) :
    ((x.right W).right Z).comp (α_ Y W Z).hom = pre (α_ X W Z).hom (x.right (W ⊗ Z)) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawRight]

/-- Strands on the left and on the right may be put there in either order. -/
theorem left_right (x : Open r X Y) :
    ((x.left W).right Z).comp (α_ W Y Z).hom = pre (α_ W X Z).hom ((x.right Z).left W) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawRight, rawLeft]

/-- The unit object on the right changes nothing. -/
theorem right_unit (x : Open r X Y) : (x.right (𝟙_ C)).comp (ρ_ Y).hom = pre (ρ_ X).hom x := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawRight]

/-- The braiding moves strands from the left to the right of a morphism with an open end. -/
theorem left_braiding (x : Open r X Y) :
    (x.left Z).comp (β_ Z Y).hom = pre (β_ Z X).hom (x.right Z) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp [rawLeft_braiding]

/-- The braiding moves strands from the right to the left of a morphism with a transparent end. -/
theorem right_braiding (hr : IsTransparent r) (x : Open r X Y) :
    (x.right Z).comp (β_ Y Z).hom = pre (β_ X Z).hom (x.left Z) := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  simp only [mk_right, mk_comp, left_mk, pre_mk, mk_eq_mk]
  exact hr.rawRight_braiding k Z

omit [MonoidalPreadditive C] in
/-- The twist may pass a morphism whose open end is transparent and absorbs the twist. -/
theorem comp_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) (hr : IsTransparent r)
    (hr' : r ≫ θ.hom.app P = r) (x : Open r X Y) :
    x.comp (θ.hom.app Y) = pre (θ.hom.app X) x := by
  obtain ⟨k, rfl⟩ := x.mk_surjective
  exact mk_eq_mk.2 (hr.comp_twist hθ hr' k)

end Open

end Quotient

end FurtherNotions.KirbyPlug
