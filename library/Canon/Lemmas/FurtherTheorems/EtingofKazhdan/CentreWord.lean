/-
The braided category of tensor words in a Hopf monoid, inside the centre of its modules.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.ModuleCentre
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Universal

/-!
# Tensor words in the centre

Let `B` be a Hopf monoid with invertible antipode in a symmetric monoidal category.  The tensor
powers of the object `B` of the centre of the category of `B`-modules form a braided category, with
the cocommutative comonoid `B` in it.  It is linear if the given category is.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.CentreWord`: the category of tensor words.
* `FurtherTheorems.EtingofKazhdan.CentreWord.braidHom`: the half-braiding of a word with a module.
-/

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance] monoidalCategoryStruct monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The tensor words in a Hopf monoid `B`, as objects of the centre of the category of its
modules. -/
structure CentreWord (B : C) where
  /-- The word. -/
  word : Word

namespace CentreWord

variable {B : C} [HopfObj B] [IsIso 𝒮[B]]

variable (B) in
/-- The object of the centre that belongs to a word. -/
def toCentre : Word → Center (Mod C B)
  | .unit => 𝟙_ _
  | .letter => centreObj B
  | .tensor a b => toCentre a ⊗ toCentre b

/-- A morphism of words is a morphism of the centre. -/
@[ext]
structure Hom (a b : CentreWord B) where
  /-- The morphism of the centre. -/
  hom : toCentre B a.word ⟶ toCentre B b.word

/-- The category of tensor words. -/
@[simps id_hom comp_hom]
instance category : Category.{v} (CentreWord B) where
  Hom a b := Hom a b
  id a := ⟨𝟙 _⟩
  comp f g := ⟨f.hom ≫ g.hom⟩

/-- Morphisms of words are equal if they are in the centre. -/
@[ext]
theorem hom_ext {a b : CentreWord B} {f g : a ⟶ b} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- An isomorphism in the centre gives one of words. -/
@[simps]
def isoMk {a b : CentreWord B} (e : toCentre B a.word ≅ toCentre B b.word) :
    a ≅ b where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- The tensor product of words. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (CentreWord B) where
  tensorObj a b := ⟨.tensor a.word b.word⟩
  whiskerLeft a _ _ f := ⟨toCentre B a.word ◁ f.hom⟩
  whiskerRight f a := ⟨f.hom ▷ toCentre B a.word⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom⟩
  tensorUnit := ⟨.unit⟩
  associator a b c := isoMk (α_ (toCentre B a.word) (toCentre B b.word) (toCentre B c.word))
  leftUnitor a := isoMk (λ_ (toCentre B a.word))
  rightUnitor a := isoMk (ρ_ (toCentre B a.word))

/-- The tensor words form a monoidal category. -/
instance monoidalCategory : MonoidalCategory (CentreWord B) where
  tensorHom_def f g := hom_ext (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id _ _ := hom_ext (MonoidalCategory.id_tensorHom_id _ _)
  tensorHom_comp_tensorHom f g f' g' :=
    hom_ext (MonoidalCategory.tensorHom_comp_tensorHom f.hom g.hom f'.hom g'.hom)
  whiskerLeft_id _ _ := hom_ext (MonoidalCategory.whiskerLeft_id _ _)
  id_whiskerRight _ _ := hom_ext (MonoidalCategory.id_whiskerRight _ _)
  associator_naturality f g h :=
    hom_ext (MonoidalCategory.associator_naturality f.hom g.hom h.hom)
  leftUnitor_naturality f := hom_ext (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := hom_ext (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon _ _ _ _ := hom_ext (MonoidalCategory.pentagon _ _ _ _)
  triangle _ _ := hom_ext (MonoidalCategory.triangle _ _)

/-- The braiding of the centre makes the category of words braided. -/
instance braidedCategory : BraidedCategory (CentreWord B) where
  braiding a b := isoMk (β_ (toCentre B a.word) (toCentre B b.word))
  braiding_naturality_right _ _ _ f :=
    hom_ext (BraidedCategory.braiding_naturality_right _ f.hom)
  braiding_naturality_left f _ := hom_ext (BraidedCategory.braiding_naturality_left f.hom _)
  hexagon_forward _ _ _ := hom_ext (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := hom_ext (BraidedCategory.hexagon_reverse _ _ _)

variable (B) in
/-- The Hopf monoid as a word. -/
abbrev letter : CentreWord B :=
  ⟨.letter⟩

/-- The Hopf monoid as a comonoid in the category of words. -/
instance : ComonObj (letter B) where
  counit := ⟨ε[centreObj B]⟩
  comul := ⟨Δ[centreObj B]⟩
  counit_comul := hom_ext (ComonObj.counit_comul (centreObj B))
  comul_counit := hom_ext (ComonObj.comul_counit (centreObj B))
  comul_assoc := hom_ext (ComonObj.comul_assoc (centreObj B))

/-- The comonoid is cocommutative. -/
instance : IsCommComonObj (letter B) where
  comul_comm := hom_ext (IsCommComonObj.comul_comm (centreObj B))

/-- The module that belongs to a word. -/
abbrev mod (a : CentreWord B) : Mod C B :=
  (toCentre B a.word).1

/-- The half-braiding of a word with a module. -/
abbrev braid (a : CentreWord B) (M : Mod C B) : a.mod ⊗ M ≅ M ⊗ a.mod :=
  (toCentre B a.word).2.β M

/-- The map underlying the half-braiding of a word with a module. -/
abbrev braidHom (a : CentreWord B) (M : Mod C B) : a.mod.X ⊗ M.X ⟶ M.X ⊗ a.mod.X :=
  (a.braid M).hom.hom

/-- The map of modules that belongs to a morphism of words. -/
abbrev Hom.map {a b : CentreWord B} (f : a ⟶ b) : a.mod ⟶ b.mod :=
  f.hom.f

/-- Morphisms of words are equal if the underlying maps are. -/
theorem hom_ext' {a b : CentreWord B} {f g : a ⟶ b} (h : (Hom.map f).hom = (Hom.map g).hom) :
    f = g :=
  hom_ext (Center.ext _ _ (Mod.hom_ext _ _ h))

/-- Morphisms of words commute with the half-braidings. -/
theorem map_braid {a b : CentreWord B} (f : a ⟶ b) (M : Mod C B) :
    (Hom.map f).hom ▷ M.X ≫ b.braidHom M = a.braidHom M ≫ M.X ◁ (Hom.map f).hom :=
  congrArg Mod.Hom.hom (f.hom.comm M)

/-- A morphism of words from a linear map that commutes with the half-braidings. -/
def ofMap {a b : CentreWord B} (f : a.mod.X ⟶ b.mod.X)
    (hf : act B a.mod.X ≫ f = B ◁ f ≫ act B b.mod.X)
    (hb : ∀ M : Mod C B, f ▷ M.X ≫ b.braidHom M = a.braidHom M ≫ M.X ◁ f) : a ⟶ b :=
  ⟨⟨Mod.Hom.mk' f hf, fun M => Mod.hom_ext _ _ (hb M)⟩⟩

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {a b : CentreWord B}

/-- The zero morphism of words. -/
instance : Zero (a ⟶ b) where
  zero := ofMap 0 (by simp) (by simp)

/-- The sum of two morphisms of words. -/
instance : Add (a ⟶ b) where
  add f g := ofMap ((Hom.map f).hom + (Hom.map g).hom) (by simp) (by simp [map_braid])

/-- The negative of a morphism of words. -/
instance : Neg (a ⟶ b) where
  neg f := ofMap (-(Hom.map f).hom) (by
    have h : B ◁ (-(Hom.map f).hom) = -(B ◁ (Hom.map f).hom) := (tensorLeft B).map_neg
    simp [h]) fun M => by
    have h1 : (-(Hom.map f).hom) ▷ M.X = -((Hom.map f).hom ▷ M.X) := (tensorRight M.X).map_neg
    have h2 : M.X ◁ (-(Hom.map f).hom) = -(M.X ◁ (Hom.map f).hom) := (tensorLeft M.X).map_neg
    rw [h1, h2, Preadditive.neg_comp, Preadditive.comp_neg, map_braid]

/-- The morphisms between two words form an abelian group. -/
instance : AddCommGroup (a ⟶ b) where
  add_assoc f g h := hom_ext' (add_assoc (Hom.map f).hom _ _)
  zero_add f := hom_ext' (zero_add (Hom.map f).hom)
  add_zero f := hom_ext' (add_zero (Hom.map f).hom)
  add_comm f g := hom_ext' (add_comm (Hom.map f).hom _)
  neg_add_cancel f := hom_ext' (neg_add_cancel (Hom.map f).hom)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The category of words is preadditive. -/
instance preadditive : Preadditive (CentreWord B) where
  add_comp _ _ _ f f' g := hom_ext' (Preadditive.add_comp _ _ _ (Hom.map f).hom _ _)
  comp_add _ _ _ f g g' := hom_ext' (Preadditive.comp_add _ _ _ (Hom.map f).hom _ _)

/-- The tensor product of words is additive. -/
instance : MonoidalPreadditive (CentreWord B) where
  whiskerLeft_zero := hom_ext' MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := hom_ext' MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add f _ := hom_ext' (MonoidalPreadditive.whiskerLeft_add (Hom.map f).hom _)
  add_whiskerRight f _ := hom_ext' (MonoidalPreadditive.add_whiskerRight (Hom.map f).hom _)

variable {R : Type w} [CommRing R] [Linear R C] [MonoidalLinear R C]

/-- The multiple of a morphism of words. -/
instance : SMul R (a ⟶ b) where
  smul r f := ofMap (r • (Hom.map f).hom) (by simp) (by simp [map_braid])

/-- The morphisms between two words form a module. -/
instance : Module R (a ⟶ b) where
  one_smul f := hom_ext' (one_smul R (Hom.map f).hom)
  mul_smul r s f := hom_ext' (mul_smul r s (Hom.map f).hom)
  smul_zero r := hom_ext' (smul_zero r)
  smul_add r f _ := hom_ext' (smul_add r (Hom.map f).hom _)
  add_smul r s f := hom_ext' (add_smul r s (Hom.map f).hom)
  zero_smul f := hom_ext' (zero_smul R (Hom.map f).hom)

/-- The category of words is linear. -/
instance linear : Linear R (CentreWord B) where
  smul_comp _ _ _ r f g := hom_ext' (Linear.smul_comp _ _ _ r (Hom.map f).hom _)
  comp_smul _ _ _ f r g := hom_ext' (Linear.comp_smul _ _ _ (Hom.map f).hom r _)

/-- The tensor product of words is linear. -/
instance : MonoidalLinear R (CentreWord B) where
  whiskerLeft_smul _ _ _ r f := hom_ext' (MonoidalLinear.whiskerLeft_smul _ r (Hom.map f).hom)
  smul_whiskerRight r _ _ f _ := hom_ext' (MonoidalLinear.smul_whiskerRight r (Hom.map f).hom _)

end Linear

end CentreWord

end FurtherTheorems.EtingofKazhdan
