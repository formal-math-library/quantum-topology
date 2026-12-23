/-
Linear structures and gradings on induced bicategories.
-/
import Canon.Bicategory.Graded
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Module.TransferInstance

/-!
# Linear structures and gradings on induced bicategories

For a map `F : B → C` into a bicategory `C`, the induced bicategory on `B` has the 1-morphisms
and 2-morphisms of `C`, wrapped in structures. It inherits the following structures of `C`.

* `FoamCat.InducedLinear.homPreadditive`, `FoamCat.InducedLinear.homLinear`: preadditive and
  linear categories of 1-morphisms, with `FoamCat.InducedLinear.homAddEquiv`; these are not
  instances.
* `FoamCat.InducedLinear.locallyPreadditive`: biadditive horizontal composition.
* `FoamCat.InducedLinear.grading`: a grading.
-/

namespace FoamCat.InducedLinear

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Bicategory.InducedBicategory

variable {B : Type*} {C : Type*} [Bicategory C] {F : B → C}

/-- A 2-morphism of an induced bicategory is a 2-morphism of the bicategory it comes from. -/
def homEquiv {a b : InducedBicategory C F} (f g : a ⟶ b) : (f ⟶ g) ≃ (f.hom ⟶ g.hom) where
  toFun η := η.hom
  invFun η := ⟨η⟩

section Preadditive

variable [∀ a b : C, Preadditive (a ⟶ b)]

/-- The categories of 1-morphisms of an induced bicategory are preadditive when those of the
bicategory it comes from are. -/
@[instance_reducible]
def homPreadditive (a b : InducedBicategory C F) : Preadditive (a ⟶ b) where
  homGroup f g := (homEquiv f g).addCommGroup
  add_comp _ _ _ _ _ _ := hom₂_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom₂_ext (Preadditive.comp_add _ _ _ _ _ _)

attribute [local instance] homPreadditive

/-- Addition of 2-morphisms in an induced bicategory is that of the underlying ones. -/
@[simp]
theorem add_hom {a b : InducedBicategory C F} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (η + θ).hom = η.hom + θ.hom := rfl

/-- Taking the underlying 2-morphism, as an additive equivalence. -/
def homAddEquiv {a b : InducedBicategory C F} (f g : a ⟶ b) : (f ⟶ g) ≃+ (f.hom ⟶ g.hom) where
  toEquiv := homEquiv f g
  map_add' := add_hom

/-- Horizontal composition in an induced bicategory is biadditive when it is in the bicategory it
comes from. -/
theorem locallyPreadditive [LocallyPreadditive C] :
    LocallyPreadditive (InducedBicategory C F) where
  whiskerLeft_add f _ _ η θ := hom₂_ext (LocallyPreadditive.whiskerLeft_add f.hom η.hom θ.hom)
  add_whiskerRight η θ h := hom₂_ext (LocallyPreadditive.add_whiskerRight η.hom θ.hom h.hom)

section Linear

variable {k : Type u} [CommRing k] [∀ a b : C, Linear k (a ⟶ b)]

/-- The categories of 1-morphisms of an induced bicategory are linear when those of the
bicategory it comes from are. -/
@[instance_reducible]
def homLinear (a b : InducedBicategory C F) : Linear k (a ⟶ b) where
  homModule f g := (homEquiv f g).module k
  smul_comp _ _ _ r f g := hom₂_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom₂_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

attribute [local instance] homLinear

/-- Whiskering on the left in an induced bicategory is linear when it is in the bicategory it
comes from. -/
theorem whiskerLeft_smul_add
    (hl : ∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g'),
      f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ)
    {a b c : InducedBicategory C F} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g') :
    f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ :=
  hom₂_ext (hl f.hom r η.hom θ.hom)

/-- Whiskering on the right in an induced bicategory is linear when it is in the bicategory it
comes from. -/
theorem smul_add_whiskerRight
    (hr : ∀ {a b c : C} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c),
      (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g)
    {a b c : InducedBicategory C F} {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c) :
    (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g :=
  hom₂_ext (hr r η.hom θ.hom g.hom)

end Linear

/-- The grading of an induced bicategory given by one of the bicategory it comes from: a
2-morphism has degree `n` when its underlying 2-morphism has. -/
@[instance_reducible]
def grading [Grading C] : Grading (InducedBicategory C F) where
  toLocallyPreadditive := locallyPreadditive
  deg f g n := (Grading.deg f.hom g.hom n).comap (homAddEquiv f g).toAddMonoidHom
  isInternal f g := by
    classical
    let e : (f ⟶ g) ≃+ (f.hom ⟶ g.hom) := homAddEquiv f g
    let φ : ∀ n, (Grading.deg f.hom g.hom n).comap e.toAddMonoidHom ≃+
        Grading.deg f.hom g.hom n := fun n =>
      { toFun := fun x => ⟨e x, x.2⟩
        invFun := fun y => ⟨e.symm y, by simp⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
        map_add' := fun x y => Subtype.ext (map_add e _ _) }
    let Φ : DirectSum ℤ (fun n => (Grading.deg f.hom g.hom n).comap e.toAddMonoidHom) ≃+
        DirectSum ℤ (fun n => Grading.deg f.hom g.hom n) := DFinsupp.mapRange.addEquiv φ
    have key : DirectSum.coeAddMonoidHom (fun n =>
          (Grading.deg f.hom g.hom n).comap e.toAddMonoidHom) =
        e.symm.toAddMonoidHom.comp ((DirectSum.coeAddMonoidHom (Grading.deg f.hom g.hom)).comp
          Φ.toAddMonoidHom) := by
      refine DirectSum.addHom_ext fun n y => ?_
      have h1 : Φ (DirectSum.of _ n y) =
          DirectSum.of (fun n => Grading.deg f.hom g.hom n) n (φ n y) :=
        DFinsupp.mapRange_single (hf := fun i => map_zero (φ i))
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply, h1,
        DirectSum.coeAddMonoidHom_of]
      exact (e.symm_apply_apply _).symm
    change Function.Bijective ⇑(DirectSum.coeAddMonoidHom fun n =>
      (Grading.deg f.hom g.hom n).comap e.toAddMonoidHom)
    rw [key]
    exact e.symm.bijective.comp ((Grading.isInternal f.hom g.hom).comp Φ.bijective)
  id_mem f := Grading.id_mem f.hom
  comp_mem hη hθ := Grading.comp_mem hη hθ
  whiskerLeft_mem f _ _ _ _ hη := Grading.whiskerLeft_mem f.hom hη
  whiskerRight_mem h hη := Grading.whiskerRight_mem h.hom hη
  associator_hom_mem f g h := Grading.associator_hom_mem f.hom g.hom h.hom
  leftUnitor_hom_mem f := Grading.leftUnitor_hom_mem f.hom
  rightUnitor_hom_mem f := Grading.rightUnitor_hom_mem f.hom

end Preadditive

end FoamCat.InducedLinear
