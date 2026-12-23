import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextsOver
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Cylinder
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contracts

/-!
# Symmetric multifusion categories identified with a given one

The symmetric multifusion categories with a braided equivalence to `Z` form a category.  It
contracts to `Z` itself: both the given category and `Z` map to the mapping cylinder of the
equivalence.

## Main definitions

* `FurtherNotions.MugerFibre.Identified Z`: the category of symmetric multifusion categories with a
  braided equivalence to `Z`.

## Main results

* `FurtherNotions.MugerFibre.Identified.contracts`: this category is contractible by natural
  transformations.
-/

universe w

open CategoryTheory MonoidalCategory FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

attribute [local instance] cylinderStruct cylinderMonoidal foldMonoidal cylinderBraided foldBraided

variable {k : Type w} [Field k]

/-- Symmetric multifusion categories with a braided equivalence to `Z`. -/
structure Identified (Z : SymmetricMultifusion k) where
  /-- The category. -/
  source : SymmetricMultifusion k
  /-- The equivalence. -/
  map : source ⟶ Z

namespace Identified

variable {Z : SymmetricMultifusion k}

/-- A morphism from `A` to `B` is a braided equivalence from `B` to `A` over `Z`, up to a monoidal
isomorphism. -/
structure Hom (A B : Identified Z) where
  /-- The equivalence. -/
  map : B.source ⟶ A.source
  /-- The isomorphism. -/
  iso : (map ≫ A.map).functor ≅ B.map.functor
  /-- It is monoidal. -/
  isMonoidal : NatTrans.IsMonoidal iso.hom

/-- Morphisms with the same equivalence and the same components are equal. -/
theorem Hom.ext' {A B : Identified Z} {f g : Hom A B} (h : f.map = g.map)
    (h' : ∀ e, HEq (f.iso.hom.app e) (g.iso.hom.app e)) : f = g := by
  obtain ⟨t, i, hi⟩ := f
  obtain ⟨t', i', hi'⟩ := g
  dsimp only at h
  subst h
  obtain rfl : i = i' := Iso.ext (NatTrans.ext (funext fun e => eq_of_heq (h' e)))
  rfl

/-- The isomorphism of a composite. -/
def compIso {A B C : Identified Z} (f : Hom A B) (g : Hom B C) :
    ((g.map ≫ f.map) ≫ A.map).functor ≅ C.map.functor :=
  Functor.isoWhiskerLeft g.map.functor f.iso ≪≫ g.iso

/-- It is monoidal. -/
theorem isMonoidal_compIso {A B C : Identified Z} (f : Hom A B) (g : Hom B C) :
    NatTrans.IsMonoidal (compIso f g).hom := by
  have := f.isMonoidal
  have := g.isMonoidal
  have h : NatTrans.IsMonoidal ((Functor.associator g.map.functor f.map.functor
    A.map.functor).hom ≫ Functor.whiskerLeft g.map.functor f.iso.hom ≫ g.iso.hom) := inferInstance
  have e : (Functor.associator g.map.functor f.map.functor A.map.functor).hom ≫
      Functor.whiskerLeft g.map.functor f.iso.hom ≫ g.iso.hom = (compIso f g).hom :=
    NatTrans.ext (funext fun _ => Category.id_comp _)
  exact e ▸ h

instance : Category (Identified Z) where
  Hom := Hom
  id A :=
    { map := 𝟙 A.source
      iso := Functor.leftUnitor A.map.functor
      isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (Functor.leftUnitor A.map.functor).hom) }
  comp f g := { map := g.map ≫ f.map, iso := compIso f g, isMonoidal := isMonoidal_compIso f g }
  id_comp _ := Hom.ext' (Category.comp_id _) fun _ => heq_of_eq (Category.id_comp _)
  comp_id _ := Hom.ext' (Category.id_comp _) fun _ => heq_of_eq (Category.comp_id _)
  assoc f g h := Hom.ext' (Category.assoc _ _ _).symm fun e => heq_of_eq
    (Category.assoc (f.iso.hom.app (g.map.functor.obj (h.map.functor.obj e)))
      (g.iso.hom.app (h.map.functor.obj e)) (h.iso.hom.app e))

noncomputable section

variable {A : Type 1} (F : A → Z.carrier)

/-- The mapping cylinder of a function to the objects of `Z`. -/
abbrev cylinder : Identified Z where
  source :=
    { carrier := Cylinder F
      isMultifusion :=
        have := Z.isMultifusion
        isMultifusion_cylinder F (𝟭 Z.carrier) Sum.inr (fun _ => Iso.refl _) k
      symmetry := fun _ _ => InducedCategory.hom_ext (Z.symmetry _ _) }
  map := { functor := fold F }

variable {F} in
/-- Morphisms from a mapping cylinder are determined by their objects and components. -/
theorem hom_ext_cylinder {X : Identified Z} {f g : cylinder F ⟶ X}
    (h : ∀ e, f.map.functor.obj e = g.map.functor.obj e)
    (h' : ∀ e, HEq (f.iso.hom.app e) (g.iso.hom.app e)) : f = g := by
  refine Hom.ext' (SymmetricMultifusion.Hom.ext' (Functor.hext h fun x y u => ?_) ?_
    fun x y => ?_) h'
  · exact cylinder_hom_heq F (a := f.iso.app x) (a' := g.iso.app x) (b := f.iso.app y)
      (b' := g.iso.app y) (h x) (h y) (h' x) (h' y) (f.iso.hom.naturality u)
      (g.iso.hom.naturality u)
  · exact cylinder_hom_heq F (a := Iso.refl _) (a' := Iso.refl _) (b := f.iso.app _)
      (b' := g.iso.app _) rfl (h _) HEq.rfl (h' _) (m := Functor.LaxMonoidal.ε X.map.functor)
      ((congrArg (· ≫ f.iso.hom.app (𝟙_ _)) (Category.id_comp _).symm).trans
        (f.isMonoidal.unit.trans (Category.id_comp _).symm))
      ((congrArg (· ≫ g.iso.hom.app (𝟙_ _)) (Category.id_comp _).symm).trans
        (g.isMonoidal.unit.trans (Category.id_comp _).symm))
  · exact cylinder_hom_heq F (a := f.iso.app x ⊗ᵢ f.iso.app y) (a' := g.iso.app x ⊗ᵢ g.iso.app y)
      (b := f.iso.app _) (b' := g.iso.app _)
      (congrArg₂ (fun a b : Cylinder F => a ⊗ b) (h x) (h y)) (h _)
      (tensorHom_heq (congrArg (fold F).obj (h x)) (congrArg (fold F).obj (h y)) (h' x) (h' y))
      (h' _) (m := Functor.LaxMonoidal.μ X.map.functor x y)
      ((congrArg (· ≫ f.iso.hom.app (x ⊗ y)) (Category.id_comp _).symm).trans
        (f.isMonoidal.tensor x y))
      ((congrArg (· ≫ g.iso.hom.app (x ⊗ y)) (Category.id_comp _).symm).trans
        (g.isMonoidal.tensor x y))

/-- The morphism from a mapping cylinder given by objects of it that are isomorphic in `Z`. -/
def fromCylinder (X : Identified Z) (r : X.source.carrier → A ⊕ Z.carrier)
    (i : ∀ e, X.map.functor.obj e ≅ Sum.elim F id (r e)) : cylinder F ⟶ X where
  map := { functor := toCylinder F X.map.functor r i }
  iso := (toCylinderIso F X.map.functor r i).symm
  isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (toCylinderIso F X.map.functor r i).inv)

/-- The mapping cylinders of the equivalences. -/
def cylinders : Identified Z ⥤ Identified Z where
  obj X := cylinder X.map.functor.obj
  map {X Y} f := fromCylinder X.map.functor.obj (cylinder Y.map.functor.obj)
    (Sum.map f.map.functor.obj id)
    (Sum.rec (fun e => (f.iso.app e).symm) fun z => Iso.refl z)
  map_id X := hom_ext_cylinder (by rintro (e | z) <;> rfl) (by rintro (e | z) <;> rfl)
  map_comp f g := hom_ext_cylinder (by rintro (e | z) <;> rfl) (by
    rintro (e | z)
    · rfl
    · exact heq_of_eq (Category.comp_id (𝟙 z)).symm)

/-- The inclusion of the given category into the mapping cylinder. -/
def cylindersId : cylinders ⟶ 𝟭 (Identified Z) where
  app X := fromCylinder X.map.functor.obj X Sum.inl fun _ => Iso.refl _
  naturality _ _ _ := hom_ext_cylinder (fun _ => rfl) fun _ =>
    heq_of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The inclusion of `Z` into the mapping cylinder. -/
def cylindersConst : cylinders ⟶ (Functor.const (Identified Z)).obj ⟨Z, 𝟙 Z⟩ where
  app X := fromCylinder X.map.functor.obj ⟨Z, 𝟙 Z⟩ Sum.inr fun _ => Iso.refl _
  naturality _ _ _ := hom_ext_cylinder (fun _ => rfl) fun _ => HEq.rfl

end

/-- **The identifications can be forgotten**: the category contracts to `Z` itself. -/
theorem contracts (Z : SymmetricMultifusion k) : Contracts (Identified Z) :=
  ⟨⟨Z, 𝟙 Z⟩, Zigzag.of_inv_hom cylindersId cylindersConst⟩

end Identified

end FurtherNotions.MugerFibre
