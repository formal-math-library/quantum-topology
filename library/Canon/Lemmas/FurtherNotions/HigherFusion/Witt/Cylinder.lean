import Canon.Lemmas.TensorCat.Equivalence.Tensor

/-!
# The mapping cylinder of a function to a category

Let `F` be a function from a type `A` to the objects of a category `B`.  The elements of `A` and the
objects of `B`, with the morphisms in `B`, form a category that is equivalent to `B`.  It has the
operations of `B`, and functors to it are functors to `B` with isomorphic values.

## Main definitions

* `FurtherNotions.MugerFibre.Cylinder F`: the mapping cylinder.
* `FurtherNotions.MugerFibre.toCylinder`: functors to the mapping cylinder.

## Main results

* `FurtherNotions.MugerFibre.isMultifusion_cylinder`: mapping cylinders of multifusion categories are
  multifusion categories.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ w

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherNotions.MugerFibre

noncomputable section

variable {A : Type u₁} {B : Type u₂} [Category.{v₂} B] (F : A → B)

/-- The mapping cylinder of a function from `A` to the objects of a category `B`: the elements of
`A` and the objects of `B`, with the morphisms in `B`. -/
abbrev Cylinder : Type (max u₁ u₂) := InducedCategory B (Sum.elim F id)

/-- The functor from the mapping cylinder to `B`. -/
abbrev fold : Cylinder F ⥤ B := inducedFunctor (Sum.elim F id)

instance : (fold F).IsEquivalence where
  essSurj := ⟨fun b => ⟨Sum.inr b, ⟨Iso.refl b⟩⟩⟩

local instance cylinderStruct [MonoidalCategory B] : MonoidalCategoryStruct (Cylinder F) where
  tensorObj X Y := Sum.inr ((fold F).obj X ⊗ (fold F).obj Y)
  whiskerLeft X _ _ h := InducedCategory.homMk ((fold F).obj X ◁ h.hom)
  whiskerRight h Y := InducedCategory.homMk (h.hom ▷ (fold F).obj Y)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := Sum.inr (𝟙_ B)
  associator X Y Z :=
    InducedCategory.isoMk (α_ ((fold F).obj X) ((fold F).obj Y) ((fold F).obj Z))
  leftUnitor X := InducedCategory.isoMk (λ_ ((fold F).obj X))
  rightUnitor X := InducedCategory.isoMk (ρ_ ((fold F).obj X))

local instance cylinderMonoidal [MonoidalCategory B] : MonoidalCategory (Cylinder F) where
  tensorHom_def f g := InducedCategory.hom_ext (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id _ _ := InducedCategory.hom_ext (MonoidalCategory.id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ :=
    InducedCategory.hom_ext (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id _ _ := InducedCategory.hom_ext (MonoidalCategory.whiskerLeft_id _ _)
  id_whiskerRight _ _ := InducedCategory.hom_ext (MonoidalCategory.id_whiskerRight _ _)
  associator_naturality _ _ _ :=
    InducedCategory.hom_ext (MonoidalCategory.associator_naturality _ _ _)
  leftUnitor_naturality _ := InducedCategory.hom_ext (MonoidalCategory.leftUnitor_naturality _)
  rightUnitor_naturality _ := InducedCategory.hom_ext (MonoidalCategory.rightUnitor_naturality _)
  pentagon _ _ _ _ := InducedCategory.hom_ext (MonoidalCategory.pentagon _ _ _ _)
  triangle _ _ := InducedCategory.hom_ext (MonoidalCategory.triangle _ _)

local instance foldMonoidal [MonoidalCategory B] : (fold F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        let x := (fold F).obj X
        let y := (fold F).obj Y
        let z := (fold F).obj Z
        exact (by simp : 𝟙 (x ⊗ y) ▷ z ≫ 𝟙 ((x ⊗ y) ⊗ z) ≫ (α_ x y z).hom =
          (α_ x y z).hom ≫ x ◁ 𝟙 (y ⊗ z) ≫ 𝟙 (x ⊗ y ⊗ z))
      left_unitality := fun X => by
        let x := (fold F).obj X
        exact (by simp : (λ_ x).hom = 𝟙 (𝟙_ B) ▷ x ≫ 𝟙 (𝟙_ B ⊗ x) ≫ (λ_ x).hom)
      right_unitality := fun X => by
        let x := (fold F).obj X
        exact (by simp : (ρ_ x).hom = x ◁ 𝟙 (𝟙_ B) ≫ 𝟙 (x ⊗ 𝟙_ B) ≫ (ρ_ x).hom) }

local instance cylinderBraided [MonoidalCategory B] [BraidedCategory B] :
    BraidedCategory (Cylinder F) where
  braiding X Y := InducedCategory.isoMk (β_ ((fold F).obj X) ((fold F).obj Y))
  braiding_naturality_right _ _ _ _ :=
    InducedCategory.hom_ext (BraidedCategory.braiding_naturality_right _ _)
  braiding_naturality_left _ _ :=
    InducedCategory.hom_ext (BraidedCategory.braiding_naturality_left _ _)
  hexagon_forward _ _ _ := InducedCategory.hom_ext (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse _ _ _ := InducedCategory.hom_ext (BraidedCategory.hexagon_reverse _ _ _)

local instance foldBraided [MonoidalCategory B] [BraidedCategory B] : (fold F).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

section Linear

variable [Preadditive B]

instance : (fold F).Additive := ⟨rfl⟩

variable {k : Type w} [Field k] [Linear k B]

instance : (fold F).Linear k := ⟨fun _ _ => rfl⟩

end Linear

section Lift

variable {D : Type u₃} [Category.{v₃} D] (G : D ⥤ B) (r : D → A ⊕ B)
  (i : ∀ d, G.obj d ≅ Sum.elim F id (r d))

/-- The functor to the mapping cylinder given by a functor to `B` and isomorphic objects of the
mapping cylinder. -/
def toCylinder : D ⥤ Cylinder F where
  obj := r
  map h := InducedCategory.homMk ((G.copyObj _ i).map h)
  map_id d := InducedCategory.hom_ext ((G.copyObj _ i).map_id d)
  map_comp a b := InducedCategory.hom_ext ((G.copyObj _ i).map_comp a b)

/-- The functor to the mapping cylinder lies over the functor to `B`. -/
def toCylinderIso : G ≅ toCylinder F G r i ⋙ fold F :=
  G.isoCopyObj _ i

instance [G.IsEquivalence] : (toCylinder F G r i).IsEquivalence :=
  have : (toCylinder F G r i ⋙ fold F).IsEquivalence :=
    Functor.isEquivalence_of_iso (toCylinderIso F G r i)
  Functor.isEquivalence_of_comp_right (toCylinder F G r i) (fold F)

instance [Preadditive B] [Preadditive D] [G.Additive] : (toCylinder F G r i).Additive :=
  have := Functor.additive_of_iso (G.isoCopyObj _ i)
  ⟨InducedCategory.hom_ext (G.copyObj _ i).map_add⟩

instance {k : Type w} [Field k] [Preadditive B] [Preadditive D] [Linear k B] [Linear k D]
    [G.Linear k] : (toCylinder F G r i).Linear k :=
  have := Functor.linear_of_iso k (G.isoCopyObj _ i)
  ⟨fun a t => InducedCategory.hom_ext ((G.copyObj _ i).map_smul t a)⟩

variable [MonoidalCategory B] [MonoidalCategory D]

instance [G.Monoidal] : (toCylinder F G r i).Monoidal :=
  let c := Functor.Monoidal.coreMonoidalTransport (G.isoCopyObj _ i)
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk c.εIso
      μIso := fun X Y => InducedCategory.isoMk (c.μIso X Y)
      μIso_hom_natural_left := fun h X => InducedCategory.hom_ext (c.μIso_hom_natural_left h X)
      μIso_hom_natural_right := fun X h => InducedCategory.hom_ext (c.μIso_hom_natural_right X h)
      associativity := fun X Y Z => InducedCategory.hom_ext (c.associativity X Y Z)
      left_unitality := fun X => InducedCategory.hom_ext (c.left_unitality X)
      right_unitality := fun X => InducedCategory.hom_ext (c.right_unitality X) }

instance [G.Monoidal] : NatTrans.IsMonoidal (toCylinderIso F G r i).hom where
  unit := (Category.id_comp _).symm
  tensor X Y := by
    exact (by simp : Functor.LaxMonoidal.μ G X Y ≫ (i (X ⊗ Y)).hom =
      ((i X).hom ⊗ₘ (i Y).hom) ≫ 𝟙 _ ≫ ((i X).inv ⊗ₘ (i Y).inv) ≫
        Functor.LaxMonoidal.μ G X Y ≫ (i (X ⊗ Y)).hom)

instance [BraidedCategory B] [BraidedCategory D] [G.Braided] : (toCylinder F G r i).Braided where
  braided X Y := InducedCategory.hom_ext (by
    exact (by simp :
      (((i X).inv ⊗ₘ (i Y).inv) ≫ Functor.LaxMonoidal.μ G X Y ≫ (i (X ⊗ Y)).hom) ≫
        (i (X ⊗ Y)).inv ≫ G.map (β_ X Y).hom ≫ (i (Y ⊗ X)).hom =
      (β_ _ _).hom ≫ ((i Y).inv ⊗ₘ (i X).inv) ≫ Functor.LaxMonoidal.μ G Y X ≫
        (i (Y ⊗ X)).hom))

include i in
/-- Mapping cylinders of multifusion categories are multifusion categories. -/
theorem isMultifusion_cylinder (k : Type w) [Field k] [Preadditive B] [Preadditive D] [Linear k B]
    [Linear k D] [G.Monoidal] [G.Additive] [G.Linear k] [G.IsEquivalence] [IsMultifusion k D] :
    IsMultifusion k (Cylinder F) :=
  let s := toCylinder F G r i
  let _ : s.asEquivalence.functor.Monoidal := inferInstanceAs s.Monoidal
  have : s.asEquivalence.functor.Additive := inferInstanceAs s.Additive
  have : s.asEquivalence.functor.Linear k := inferInstanceAs (s.Linear k)
  IsMultifusion.of_equivalence k s.asEquivalence

end Lift

/-- Morphisms of the mapping cylinder are determined by their values in `B`, up to isomorphisms. -/
theorem cylinder_hom_heq {x x' y y' : Cylinder F} (hx : x = x') (hy : y = y') {u : x ⟶ y}
    {u' : x' ⟶ y'} {p q : B} {a : (fold F).obj x ≅ p} {a' : (fold F).obj x' ≅ p}
    {b : (fold F).obj y ≅ q} {b' : (fold F).obj y' ≅ q} (ha : HEq a.hom a'.hom)
    (hb : HEq b.hom b'.hom) {m : p ⟶ q} (h : u.hom ≫ b.hom = a.hom ≫ m)
    (h' : u'.hom ≫ b'.hom = a'.hom ≫ m) : HEq u u' := by
  subst hx hy
  obtain rfl := Iso.ext (eq_of_heq ha)
  obtain rfl := Iso.ext (eq_of_heq hb)
  exact heq_of_eq (InducedCategory.hom_ext ((cancel_mono b.hom).mp (h.trans h'.symm)))

/-- Tensor products of equal morphisms between equal objects are equal. -/
theorem tensorHom_heq [MonoidalCategory B] {x x' y y' p q : B} (hx : x = x') (hy : y = y')
    {a : x ⟶ p} {a' : x' ⟶ p} {b : y ⟶ q} {b' : y' ⟶ q} (ha : HEq a a') (hb : HEq b b') :
    HEq (a ⊗ₘ b) (a' ⊗ₘ b') := by
  subst hx hy
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

end

end FurtherNotions.MugerFibre
