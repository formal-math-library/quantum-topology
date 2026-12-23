/-
The universal linear symmetric monoidal category with a deformed cocommutative Hopf monoid.
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The universal deformed cocommutative Hopf monoid

Let `h` be an element of the commutative ring `R`.  A Hopf monoid `B` in an `R`-linear symmetric
monoidal category is cocommutative modulo `h` if `Δ ≫ β - Δ = h • d` for a map `d : B ⟶ B ⊗ B`.
This file constructs the universal such Hopf monoid among those for which `h` is a nonzerodivisor:
morphisms are terms in the structure maps, and two terms are identified if they agree in every
model.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Model`: a Hopf monoid that is cocommutative modulo `h`.
* `FurtherTheorems.EtingofKazhdan.Word`, `FurtherTheorems.EtingofKazhdan.HopfTerm`: tensor words in one
  letter and the terms between them.
* `FurtherTheorems.EtingofKazhdan.Universal`: the universal category.
* `FurtherTheorems.EtingofKazhdan.universalModel`: the universal model.

## Main results

* `FurtherTheorems.EtingofKazhdan.Universal.hom_ext`: morphisms of the universal category are equal if
  they agree in every model.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

/-- A Hopf monoid with invertible antipode in an `R`-linear symmetric monoidal category on whose
morphisms `h` is a nonzerodivisor, with a map `d` that measures the failure of cocommutativity. -/
structure Model {R : Type} [CommRing R] (h : R) where
  /-- The category. -/
  C : Type (w + 1)
  [category : Category.{w} C]
  [preadditive : Preadditive C]
  [linear : Linear R C]
  [monoidalCategory : MonoidalCategory C]
  [monoidalPreadditive : MonoidalPreadditive C]
  [monoidalLinear : MonoidalLinear R C]
  [symmetricCategory : SymmetricCategory C]
  /-- The element `h` is a nonzerodivisor on morphisms. -/
  eq_zero_of_smul : ∀ {X Y : C} {f : X ⟶ Y}, h • f = 0 → f = 0
  /-- The Hopf monoid. -/
  B : C
  [hopfObj : HopfObj B]
  [isIso_antipode : IsIso (𝒮[B] : B ⟶ B)]
  /-- The difference of the opposite comultiplication and the comultiplication, divided by `h`. -/
  d : B ⟶ B ⊗ B
  smul_d : h • d = Δ[B] ≫ (β_ B B).hom - Δ[B]

section

variable {R : Type} [CommRing R] {h : R} (M : Model.{w} h)

instance : Category.{w} M.C :=
  M.category

instance : Preadditive M.C :=
  M.preadditive

instance : Linear R M.C :=
  M.linear

instance : MonoidalCategory M.C :=
  M.monoidalCategory

instance : MonoidalPreadditive M.C :=
  M.monoidalPreadditive

instance : MonoidalLinear R M.C :=
  M.monoidalLinear

instance : SymmetricCategory M.C :=
  M.symmetricCategory

instance : HopfObj M.B :=
  M.hopfObj

instance : IsIso (𝒮[M.B] : M.B ⟶ M.B) :=
  M.isIso_antipode

end

/-- Tensor words in one letter. -/
inductive Word : Type
  /-- The empty word. -/
  | unit : Word
  /-- The letter. -/
  | letter : Word
  /-- The tensor product of two words. -/
  | tensor (a b : Word) : Word

/-- Terms in the structure maps of a Hopf monoid with a map `d`, with coefficients in `R`. -/
inductive HopfTerm (R : Type) : Word → Word → Type w
  /-- The identity. -/
  | id (a : Word) : HopfTerm R a a
  /-- The composite. -/
  | comp {a b c : Word} (f : HopfTerm R a b) (g : HopfTerm R b c) : HopfTerm R a c
  /-- The tensor product with an identity on the left. -/
  | whiskerLeft (a : Word) {b c : Word} (f : HopfTerm R b c) :
      HopfTerm R (.tensor a b) (.tensor a c)
  /-- The tensor product with an identity on the right. -/
  | whiskerRight {b c : Word} (f : HopfTerm R b c) (a : Word) :
      HopfTerm R (.tensor b a) (.tensor c a)
  /-- The associator. -/
  | associator (a b c : Word) : HopfTerm R (.tensor (.tensor a b) c) (.tensor a (.tensor b c))
  /-- The inverse associator. -/
  | associatorInv (a b c : Word) : HopfTerm R (.tensor a (.tensor b c)) (.tensor (.tensor a b) c)
  /-- The left unitor. -/
  | leftUnitor (a : Word) : HopfTerm R (.tensor .unit a) a
  /-- The inverse left unitor. -/
  | leftUnitorInv (a : Word) : HopfTerm R a (.tensor .unit a)
  /-- The right unitor. -/
  | rightUnitor (a : Word) : HopfTerm R (.tensor a .unit) a
  /-- The inverse right unitor. -/
  | rightUnitorInv (a : Word) : HopfTerm R a (.tensor a .unit)
  /-- The braiding. -/
  | braiding (a b : Word) : HopfTerm R (.tensor a b) (.tensor b a)
  /-- The zero map. -/
  | zero (a b : Word) : HopfTerm R a b
  /-- The sum. -/
  | add {a b : Word} (f g : HopfTerm R a b) : HopfTerm R a b
  /-- The multiple by a scalar. -/
  | smul {a b : Word} (r : R) (f : HopfTerm R a b) : HopfTerm R a b
  /-- The multiplication. -/
  | mul : HopfTerm R (.tensor .letter .letter) .letter
  /-- The unit. -/
  | one : HopfTerm R .unit .letter
  /-- The comultiplication. -/
  | comul : HopfTerm R .letter (.tensor .letter .letter)
  /-- The counit. -/
  | counit : HopfTerm R .letter .unit
  /-- The antipode. -/
  | antipode : HopfTerm R .letter .letter
  /-- The inverse of the antipode. -/
  | antipodeInv : HopfTerm R .letter .letter
  /-- The map that measures the failure of cocommutativity. -/
  | cobracket : HopfTerm R .letter (.tensor .letter .letter)

/-- The tensor power of an object that belongs to a word. -/
def Word.obj {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) : Word → C
  | .unit => 𝟙_ C
  | .letter => B
  | .tensor a b => obj B a ⊗ obj B b

/-- Maps like the structure maps of a Hopf monoid and a map to the tensor square, without laws. -/
@[ext]
structure HopfMaps {C : Type u} [Category.{v} C] [MonoidalCategory C] (B : C) where
  /-- The multiplication. -/
  mul : B ⊗ B ⟶ B
  /-- The unit. -/
  one : 𝟙_ C ⟶ B
  /-- The comultiplication. -/
  comul : B ⟶ B ⊗ B
  /-- The counit. -/
  counit : B ⟶ 𝟙_ C
  /-- The antipode. -/
  antipode : B ⟶ B
  /-- The inverse of the antipode. -/
  antipodeInv : B ⟶ B
  /-- The map to the tensor square. -/
  cobracket : B ⟶ B ⊗ B

/-- The value of a term; the scalars act through a ring homomorphism. -/
def HopfMaps.eval {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : C} (D : HopfMaps B)
    {R : Type} {S : Type*} [CommRing R] [CommRing S] [Preadditive C] [Linear S C]
    [BraidedCategory C] (ρ : R →+* S) : {a b : Word} → HopfTerm R a b → (a.obj B ⟶ b.obj B)
  | _, _, .id a => 𝟙 (a.obj B)
  | _, _, .comp f g => D.eval ρ f ≫ D.eval ρ g
  | _, _, .whiskerLeft a f => a.obj B ◁ D.eval ρ f
  | _, _, .whiskerRight f a => D.eval ρ f ▷ a.obj B
  | _, _, .associator a b c => (α_ (a.obj B) (b.obj B) (c.obj B)).hom
  | _, _, .associatorInv a b c => (α_ (a.obj B) (b.obj B) (c.obj B)).inv
  | _, _, .leftUnitor a => (λ_ (a.obj B)).hom
  | _, _, .leftUnitorInv a => (λ_ (a.obj B)).inv
  | _, _, .rightUnitor a => (ρ_ (a.obj B)).hom
  | _, _, .rightUnitorInv a => (ρ_ (a.obj B)).inv
  | _, _, .braiding a b => (β_ (a.obj B) (b.obj B)).hom
  | _, _, .zero a b => (0 : a.obj B ⟶ b.obj B)
  | _, _, .add f g => D.eval ρ f + D.eval ρ g
  | _, _, .smul r f => ρ r • D.eval ρ f
  | _, _, .mul => D.mul
  | _, _, .one => D.one
  | _, _, .comul => D.comul
  | _, _, .counit => D.counit
  | _, _, .antipode => D.antipode
  | _, _, .antipodeInv => D.antipodeInv
  | _, _, .cobracket => D.cobracket

namespace Model

variable {R : Type} [CommRing R] {h : R} (M : Model.{w} h)

/-- The structure maps of a model. -/
@[simps]
def maps : HopfMaps M.B where
  mul := μ[M.B]
  one := η[M.B]
  comul := Δ[M.B]
  counit := ε[M.B]
  antipode := 𝒮[M.B]
  antipodeInv := inv (𝒮[M.B] : M.B ⟶ M.B)
  cobracket := M.d

/-- The value of a term in a model. -/
abbrev eval {a b : Word} (t : HopfTerm R a b) : a.obj M.B ⟶ b.obj M.B :=
  M.maps.eval (RingHom.id R) t

end Model

/-- The objects of the universal category: the tensor words in one letter. -/
structure Universal {R : Type} (h : R) : Type (w + 1) where
  /-- The word. -/
  word : Word

namespace Universal

variable {R : Type} [CommRing R] (h : R)

/-- Two terms are identified if they agree in every model. -/
def setoid (a b : Word) : Setoid (HopfTerm.{w} R a b) where
  r s t := ∀ M : Model.{w} h, M.eval s = M.eval t
  iseqv := ⟨fun _ _ => rfl, fun H M => (H M).symm, fun H H' M => (H M).trans (H' M)⟩

variable {h}

/-- Morphisms of the universal category: terms, up to equality in every model. -/
def Hom (X Y : Universal.{w} h) : Type w :=
  Quotient (setoid.{w} h X.word Y.word)

/-- The class of a term in the quotient. -/
def homMk {a b : Word} (t : HopfTerm.{w} R a b) : Hom.{w} (h := h) ⟨a⟩ ⟨b⟩ :=
  Quotient.mk _ t

/-- Terms that agree in every model have the same class. -/
theorem homMk_eq {a b : Word} {s t : HopfTerm.{w} R a b}
    (H : ∀ M : Model.{w} h, M.eval s = M.eval t) : homMk.{w} (h := h) s = homMk t :=
  Quotient.sound H

instance category : Category.{w} (Universal.{w} h) where
  Hom X Y := Hom.{w} X Y
  id X := homMk (.id X.word)
  comp f g := Quotient.liftOn₂ f g (fun f g => homMk (.comp f g)) fun _ _ _ _ hf hg =>
    homMk_eq fun M => congrArg₂ (· ≫ ·) (hf M) (hg M)
  id_comp f := Quotient.inductionOn f fun f => homMk_eq fun M => Category.id_comp (M.eval f)
  comp_id f := Quotient.inductionOn f fun f => homMk_eq fun M => Category.comp_id (M.eval f)
  assoc f g k := Quotient.inductionOn₃ f g k fun f g k =>
    homMk_eq fun M => Category.assoc (M.eval f) (M.eval g) (M.eval k)

/-- The class of a term. -/
def ofTerm {a b : Word} (t : HopfTerm.{w} R a b) :
    (⟨a⟩ : Universal.{w} h) ⟶ (⟨b⟩ : Universal.{w} h) :=
  homMk.{w} t

/-- A property of the classes of all terms holds for all morphisms. -/
theorem ind {X Y : Universal.{w} h} {P : (X ⟶ Y) → Prop}
    (H : ∀ t : HopfTerm.{w} R X.word Y.word, P (ofTerm t)) (f : X ⟶ Y) : P f :=
  Quotient.inductionOn f H

end Universal

/-- The functor from the universal category that belongs to a model. -/
@[simps! obj]
def Model.functor {R : Type} [CommRing R] {h : R} (M : Model.{w} h) :
    Universal.{w} h ⥤ M.C where
  obj X := X.word.obj M.B
  map f := Quotient.liftOn f M.eval fun _ _ H => H M
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

namespace Universal

variable {R : Type} [CommRing R] {h : R}

/-- Morphisms of the universal category with the same value in every model are equal. -/
theorem hom_ext {X Y : Universal.{w} h} {f g : X ⟶ Y}
    (H : ∀ M : Model.{w} h, M.functor.map f = M.functor.map g) : f = g := by
  induction f using ind with | _ f
  induction g using ind with | _ g
  exact homMk_eq H

instance (X Y : Universal.{w} h) : Add (X ⟶ Y) where
  add f g := Quotient.liftOn₂ f g (fun f g => homMk (.add f g)) fun _ _ _ _ hf hg =>
    homMk_eq fun M => congrArg₂ (· + ·) (hf M) (hg M)

instance (X Y : Universal.{w} h) : SMul R (X ⟶ Y) where
  smul r f := Quotient.liftOn f (fun f => homMk (.smul r f)) fun _ _ hf =>
    homMk_eq fun M => congrArg (r • ·) (hf M)

instance (X Y : Universal.{w} h) : Neg (X ⟶ Y) where
  neg f := (-1 : R) • f

instance (X Y : Universal.{w} h) : Zero (X ⟶ Y) where
  zero := ofTerm (.zero X.word Y.word)

/-- The functor of a model is additive. -/
theorem functor_map_add' (M : Model.{w} h) {X Y : Universal.{w} h} (f g : X ⟶ Y) :
    M.functor.map (f + g) = M.functor.map f + M.functor.map g := by
  induction f using ind with | _ f
  induction g using ind with | _ g
  rfl

/-- The functor of a model respects scalars. -/
theorem functor_map_smul' (M : Model.{w} h) {X Y : Universal.{w} h} (r : R) (f : X ⟶ Y) :
    M.functor.map (r • f) = r • M.functor.map f := by
  induction f using ind with | _ f
  rfl

/-- The functor of a model preserves zero. -/
theorem functor_map_zero' (M : Model.{w} h) (X Y : Universal.{w} h) :
    M.functor.map (0 : X ⟶ Y) = 0 :=
  rfl

instance (X Y : Universal.{w} h) : AddCommGroup (X ⟶ Y) where
  add_assoc f g k := hom_ext fun M => by simp only [functor_map_add', add_assoc]
  zero_add f := hom_ext fun M => by simp only [functor_map_add', functor_map_zero', zero_add]
  add_zero f := hom_ext fun M => by simp only [functor_map_add', functor_map_zero', add_zero]
  add_comm f g := hom_ext fun M => by simp only [functor_map_add', add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := hom_ext fun M => by
    change M.functor.map ((-1 : R) • f + f) = _
    simp only [functor_map_add', functor_map_smul', functor_map_zero', neg_smul, one_smul,
      neg_add_cancel]

instance (X Y : Universal.{w} h) : Module R (X ⟶ Y) where
  one_smul f := hom_ext fun M => by simp only [functor_map_smul', one_smul]
  mul_smul r s f := hom_ext fun M => by simp only [functor_map_smul', mul_smul]
  smul_zero r := hom_ext fun M => by simp only [functor_map_smul', functor_map_zero', smul_zero]
  smul_add r f g := hom_ext fun M => by simp only [functor_map_smul', functor_map_add', smul_add]
  add_smul r s f := hom_ext fun M => by simp only [functor_map_smul', functor_map_add', add_smul]
  zero_smul f := hom_ext fun M => by simp only [functor_map_smul', functor_map_zero', zero_smul]

instance preadditive : Preadditive (Universal.{w} h) where
  add_comp X Y Z f f' g := hom_ext fun M => by
    simp only [functor_map_add', Functor.map_comp, Preadditive.add_comp]
  comp_add X Y Z f g g' := hom_ext fun M => by
    simp only [functor_map_add', Functor.map_comp, Preadditive.comp_add]

instance (M : Model.{w} h) : M.functor.Additive where
  map_add := functor_map_add' M _ _

instance linear : Linear R (Universal.{w} h) where
  smul_comp X Y Z r f g := hom_ext fun M => by
    simp only [functor_map_smul', Functor.map_comp, Linear.smul_comp]
  comp_smul X Y Z f r g := hom_ext fun M => by
    simp only [functor_map_smul', Functor.map_comp, Linear.comp_smul]

instance (M : Model.{w} h) : M.functor.Linear R where
  map_smul f r := functor_map_smul' M r f

instance monoidalCategoryStruct : MonoidalCategoryStruct (Universal.{w} h) where
  tensorObj X Y := ⟨.tensor X.word Y.word⟩
  tensorUnit := ⟨.unit⟩
  whiskerLeft X _ _ f := Quotient.liftOn f (fun f => homMk (.whiskerLeft X.word f)) fun _ _ hf =>
    homMk_eq fun M => congrArg (X.word.obj M.B ◁ ·) (hf M)
  whiskerRight f X := Quotient.liftOn f (fun f => homMk (.whiskerRight f X.word)) fun _ _ hf =>
    homMk_eq fun M => congrArg (· ▷ X.word.obj M.B) (hf M)
  associator X Y Z :=
    { hom := ofTerm (.associator X.word Y.word Z.word)
      inv := ofTerm (.associatorInv X.word Y.word Z.word)
      hom_inv_id := hom_ext fun _ => Iso.hom_inv_id (α_ _ _ _)
      inv_hom_id := hom_ext fun _ => Iso.inv_hom_id (α_ _ _ _) }
  leftUnitor X :=
    { hom := ofTerm (.leftUnitor X.word)
      inv := ofTerm (.leftUnitorInv X.word)
      hom_inv_id := hom_ext fun _ => Iso.hom_inv_id (λ_ _)
      inv_hom_id := hom_ext fun _ => Iso.inv_hom_id (λ_ _) }
  rightUnitor X :=
    { hom := ofTerm (.rightUnitor X.word)
      inv := ofTerm (.rightUnitorInv X.word)
      hom_inv_id := hom_ext fun _ => Iso.hom_inv_id (ρ_ _)
      inv_hom_id := hom_ext fun _ => Iso.inv_hom_id (ρ_ _) }

/-- The functor of a model respects whiskering on the left. -/
theorem functor_map_whiskerLeft (M : Model.{w} h) (X : Universal.{w} h) {Y Z : Universal.{w} h}
    (f : Y ⟶ Z) : M.functor.map (X ◁ f) = M.functor.obj X ◁ M.functor.map f := by
  induction f using ind with | _ f
  rfl

/-- The functor of a model respects whiskering on the right. -/
theorem functor_map_whiskerRight (M : Model.{w} h) {Y Z : Universal.{w} h} (f : Y ⟶ Z)
    (X : Universal.{w} h) : M.functor.map (f ▷ X) = M.functor.map f ▷ M.functor.obj X := by
  induction f using ind with | _ f
  rfl

/-- The functor of a model respects tensor products of morphisms. -/
theorem functor_map_tensorHom (M : Model.{w} h) {X Y X' Y' : Universal.{w} h} (f : X ⟶ Y)
    (g : X' ⟶ Y') : M.functor.map (f ⊗ₘ g) = M.functor.map f ⊗ₘ M.functor.map g := by
  induction f using ind with | _ f
  induction g using ind with | _ g
  exact (MonoidalCategory.tensorHom_def (M.eval f) (M.eval g)).symm

instance monoidalCategory : MonoidalCategory (Universal.{w} h) where
  tensorHom_def f g := rfl
  id_tensorHom_id X Y := hom_ext fun M => by
    rw [functor_map_tensorHom]
    exact MonoidalCategory.id_tensorHom_id (X.word.obj M.B) (Y.word.obj M.B)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext fun M => by
    simp only [Functor.map_comp, functor_map_tensorHom]
    exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
  whiskerLeft_id X Y := hom_ext fun M =>
    MonoidalCategory.whiskerLeft_id (X.word.obj M.B) (Y.word.obj M.B)
  id_whiskerRight X Y := hom_ext fun M =>
    MonoidalCategory.id_whiskerRight (X.word.obj M.B) (Y.word.obj M.B)
  associator_naturality f₁ f₂ f₃ := hom_ext fun M => by
    simp only [Functor.map_comp, functor_map_tensorHom]
    exact MonoidalCategory.associator_naturality _ _ _
  leftUnitor_naturality f := hom_ext fun M => by
    induction f using ind with | _ f
    exact MonoidalCategory.leftUnitor_naturality (M.eval f)
  rightUnitor_naturality f := hom_ext fun M => by
    induction f using ind with | _ f
    exact MonoidalCategory.rightUnitor_naturality (M.eval f)
  pentagon W X Y Z := hom_ext fun M => MonoidalCategory.pentagon _ _ _ _
  triangle X Y := hom_ext fun M => MonoidalCategory.triangle _ _

instance : MonoidalPreadditive (Universal.{w} h) where
  whiskerLeft_zero := hom_ext fun M => MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := hom_ext fun M => MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f g := hom_ext fun M => by
    simp only [functor_map_add', functor_map_whiskerLeft, MonoidalPreadditive.whiskerLeft_add]
    rfl
  add_whiskerRight f g := hom_ext fun M => by
    simp only [functor_map_add', functor_map_whiskerRight, MonoidalPreadditive.add_whiskerRight]
    rfl

instance : MonoidalLinear R (Universal.{w} h) where
  whiskerLeft_smul X _ _ r f := hom_ext fun M => by
    simp only [functor_map_smul', functor_map_whiskerLeft, MonoidalLinear.whiskerLeft_smul]
    rfl
  smul_whiskerRight r _ _ f X := hom_ext fun M => by
    simp only [functor_map_smul', functor_map_whiskerRight, MonoidalLinear.smul_whiskerRight]
    rfl

instance symmetricCategory : SymmetricCategory (Universal.{w} h) where
  braiding X Y :=
    { hom := ofTerm (.braiding X.word Y.word)
      inv := ofTerm (.braiding Y.word X.word)
      hom_inv_id := hom_ext fun _ => SymmetricCategory.symmetry _ _
      inv_hom_id := hom_ext fun _ => SymmetricCategory.symmetry _ _ }
  braiding_naturality_right X _ _ f := hom_ext fun M => by
    induction f using ind with | _ f
    exact BraidedCategory.braiding_naturality_right _ (M.eval f)
  braiding_naturality_left f X := hom_ext fun M => by
    induction f using ind with | _ f
    exact BraidedCategory.braiding_naturality_left (M.eval f) _
  hexagon_forward X Y Z := hom_ext fun M => BraidedCategory.hexagon_forward _ _ _
  hexagon_reverse X Y Z := hom_ext fun M => BraidedCategory.hexagon_reverse _ _ _
  symmetry X Y := hom_ext fun M => SymmetricCategory.symmetry _ _

/-- The universal Hopf monoid. -/
instance hopfObj : HopfObj (⟨.letter⟩ : Universal.{w} h) where
  one := ofTerm .one
  mul := ofTerm .mul
  counit := ofTerm .counit
  comul := ofTerm .comul
  antipode := ofTerm .antipode
  one_mul := hom_ext fun M => MonObj.one_mul M.B
  mul_one := hom_ext fun M => MonObj.mul_one M.B
  mul_assoc := hom_ext fun M => MonObj.mul_assoc M.B
  counit_comul := hom_ext fun M => ComonObj.counit_comul M.B
  comul_counit := hom_ext fun M => ComonObj.comul_counit M.B
  comul_assoc := hom_ext fun M => ComonObj.comul_assoc M.B
  mul_comul := hom_ext fun M => by
    simp only [Functor.map_comp, functor_map_tensorHom]
    exact BimonObj.mul_comul M.B
  one_comul := hom_ext fun M => by
    simp only [MonObj.tensorObj.one_def, Functor.map_comp, functor_map_tensorHom]
    exact BimonObj.one_comul M.B
  mul_counit := hom_ext fun M => by
    simp only [Comon.tensorObj_counit, Functor.map_comp, functor_map_tensorHom]
    exact BimonObj.mul_counit M.B
  one_counit := hom_ext fun M => BimonObj.one_counit M.B
  antipode_left := hom_ext fun M => HopfObj.antipode_left M.B
  antipode_right := hom_ext fun M => HopfObj.antipode_right M.B

instance isIso_antipode :
    IsIso (𝒮[(⟨.letter⟩ : Universal.{w} h)] : (⟨.letter⟩ : Universal.{w} h) ⟶ ⟨.letter⟩) :=
  ⟨ofTerm .antipodeInv, hom_ext fun M => IsIso.hom_inv_id 𝒮[M.B],
    hom_ext fun M => IsIso.inv_hom_id 𝒮[M.B]⟩

end Universal

/-- The universal model. -/
@[simps]
def universalModel {R : Type} [CommRing R] (h : R) : Model.{w} h where
  C := Universal.{w} h
  eq_zero_of_smul {X Y f} hf := Universal.hom_ext fun M => M.eq_zero_of_smul <| by
    rw [← Universal.functor_map_smul', hf]
    rfl
  B := ⟨.letter⟩
  d := Universal.ofTerm .cobracket
  smul_d := Universal.hom_ext fun M => by
    rw [Functor.map_smul, Functor.map_sub]
    exact M.smul_d

end FurtherTheorems.EtingofKazhdan
