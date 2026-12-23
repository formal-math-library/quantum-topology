/-
The 2-categories of squares between points of a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.TwoCatCore
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Cells

/-!
# Squares between points

Let `p i` be a 1-morphism from every object `i` of a linear Gray category `D` to one object `t`.  A
square from `i` to `j` is a 1-morphism `x` from `i` to `j` and an endomorphism `y` of `t` with an
equivalence `x ⊗ p j ≃ p i ⊗ y`.

## Main definitions

* `PathObj D p i j`: the squares from `i` to `j`.
* `pathHom D p i j`: the 2-category of squares.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open GrayCategories (TwoCatCore)

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {t : ι}
  (p : ∀ i, D.hom i t)

/-- A square between two points. -/
structure PathObj (i j : ι) where
  /-- The first side. -/
  fst : D.hom i j
  /-- The second side, an endomorphism of the last object. -/
  snd : D.hom t t
  /-- The comparison. -/
  arrow : D.tensor fst (p j) ⟶ D.tensor (p i) snd
  /-- It is an equivalence. -/
  isEquivalence : Bicategory.IsEquivalence arrow

namespace PathObj

variable {D p} {i j : ι}

/-- A 1-morphism of squares. -/
structure Hom (x y : PathObj D p i j) where
  /-- The 1-morphism of the first sides. -/
  fst : x.fst ⟶ y.fst
  /-- The 1-morphism of the second sides. -/
  snd : x.snd ⟶ y.snd
  /-- They commute with the comparisons. -/
  iso : ((D.right (p j)).map _ _).obj fst ≫ y.arrow ≅ x.arrow ≫ ((D.left (p i)).map _ _).obj snd

variable {x y z : PathObj D p i j}

/-- 1-morphisms of squares are equal if their sides and the elements of their isomorphisms are. -/
theorem Hom.ext_cell {f g : Hom x y} (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd)
    (h : cell f.iso.hom = cell g.iso.hom) : f = g := by
  obtain ⟨f, f', e⟩ := f
  obtain ⟨g, g', e'⟩ := g
  obtain rfl : f = g := h₁
  obtain rfl : f' = g' := h₂
  obtain rfl := Iso.ext (cell_injective h)
  rfl

/-- The 2-morphisms are those of the first sides. -/
instance (x y : PathObj D p i j) : Category.{u} (Hom x y) where
  Hom f g := f.fst ⟶ g.fst
  id f := 𝟙 f.fst
  comp η θ := η ≫ θ
  id_comp η := Category.id_comp (X := _) η
  comp_id η := Category.comp_id η
  assoc η θ κ := Category.assoc η θ κ

instance (x y : PathObj D p i j) : Preadditive (Hom x y) where
  homGroup f g := inferInstanceAs (AddCommGroup (f.fst ⟶ g.fst))
  add_comp f g h := Preadditive.add_comp f.fst g.fst h.fst
  comp_add f g h := Preadditive.comp_add f.fst g.fst h.fst

instance (x y : PathObj D p i j) : Linear k (Hom x y) where
  homModule f g := inferInstanceAs (Module k (f.fst ⟶ g.fst))
  smul_comp f g h := Linear.smul_comp f.fst g.fst h.fst
  comp_smul f g h := Linear.comp_smul f.fst g.fst h.fst

/-- The identity of a square. -/
def Hom.id (x : PathObj D p i j) : Hom x x where
  fst := 𝟙 x.fst
  snd := 𝟙 x.snd
  iso := eqToIso (by
    rw [(D.right _).map_id, (D.left _).map_id, Bicategory.Strict.id_comp,
      Bicategory.Strict.comp_id])

/-- The isomorphism of an identity is trivial. -/
theorem Hom.cell_iso_id (x : PathObj D p i j) : cell (Hom.id x).iso.hom = 1 := by
  rw [Hom.id, eqToIso.hom, cell_eqToHom]

/-- The composite of two 1-morphisms of squares. -/
def Hom.comp (f : Hom x y) (g : Hom y z) : Hom x z where
  fst := f.fst ≫ g.fst
  snd := f.snd ≫ g.snd
  iso := whiskerRightIso (eqToIso ((D.right _).map_comp _ _)) z.arrow ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ g.iso ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso f.iso _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso x.arrow (eqToIso ((D.left _).map_comp _ _).symm)

/-- The first side of a composite. -/
theorem Hom.comp_fst (f : Hom x y) (g : Hom y z) : (f.comp g).fst = f.fst ≫ g.fst := rfl

/-- The second side of a composite. -/
theorem Hom.comp_snd (f : Hom x y) (g : Hom y z) : (f.comp g).snd = f.snd ≫ g.snd := rfl

/-- The isomorphism of a composite. -/
theorem Hom.cell_iso_comp (f : Hom x y) (g : Hom y z) : cell (f.comp g).iso.hom =
    left (((D.right (p j)).map _ _).obj f.fst) (cell g.iso.hom) *
      right (((D.left (p i)).map _ _).obj g.snd) (cell f.iso.hom) := by
  simp only [Hom.comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom,
    Iso.symm_hom, cell_comp, cell_associator_hom, cell_associator_inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, cell_eqToHom, one_mul, mul_one, left_cell,
    right_cell]

/-- Identities are neutral on the left. -/
theorem Hom.id_comp (f : Hom x y) : (Hom.id x).comp f = f :=
  ext_cell (Bicategory.Strict.id_comp _) (Bicategory.Strict.id_comp _) (by
    rw [cell_iso_comp, cell_iso_id, map_one, mul_one, Hom.id, (D.right _).map_id, left_id_cell])

/-- Identities are neutral on the right. -/
theorem Hom.comp_id (f : Hom x y) : f.comp (Hom.id y) = f :=
  ext_cell (Bicategory.Strict.comp_id _) (Bicategory.Strict.comp_id _) (by
    rw [cell_iso_comp, cell_iso_id, map_one, one_mul, Hom.id, (D.left _).map_id, right_id_cell])

/-- Composition of 1-morphisms of squares is associative. -/
theorem Hom.assoc {z' : PathObj D p i j} (f : Hom x y) (g : Hom y z) (h : Hom z z') :
    (f.comp g).comp h = f.comp (g.comp h) :=
  ext_cell (Bicategory.Strict.assoc _ _ _) (Bicategory.Strict.assoc _ _ _) (by
    rw [cell_iso_comp, cell_iso_comp, cell_iso_comp, cell_iso_comp]
    simp only [comp_fst, comp_snd, (D.right _).map_comp, (D.left _).map_comp, left_comp_apply,
      right_comp_apply, map_mul, mul_assoc, left_right_apply])

end PathObj

variable (i j : ι)

/-- The 2-category of squares. -/
def pathHom : TwoCatCore.{w, u} k where
  Obj := PathObj D p i j
  Hom := PathObj.Hom
  homFinite x y := ⟨fun f g =>
    (LocallyLinear.homFinite (k := k) x.fst y.fst).finiteDimensional_hom f.fst g.fst⟩
  one := PathObj.Hom.id
  mul := PathObj.Hom.comp
  one_mul := PathObj.Hom.id_comp
  mul_one := PathObj.Hom.comp_id
  mul_assoc := PathObj.Hom.assoc
  left f _ _ κ := f.fst ◁ κ
  right θ g := θ ▷ g.fst
  left_id f g := whiskerLeft_id f.fst g.fst
  left_comp f _ _ _ κ κ' := whiskerLeft_comp f.fst κ κ'
  right_id f g := id_whiskerRight f.fst g.fst
  right_comp θ θ' g := comp_whiskerRight θ θ' g.fst
  left_add f _ _ κ κ' := LocallyLinear.whiskerLeft_add (k := k) f.fst κ κ'
  left_smul f _ _ c κ := LocallyLinear.whiskerLeft_smul f.fst c κ
  right_add θ θ' g := LocallyLinear.add_whiskerRight (k := k) θ θ' g.fst
  right_smul c θ g := LocallyLinear.smul_whiskerRight c θ g.fst
  exchange θ κ := whisker_exchange θ κ
  one_left θ := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.id_comp _))
    (heq_of_eq (Bicategory.Strict.id_comp _)) (cell_id_whiskerLeft (B := D.hom i j) θ)
  right_one θ := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.comp_id _))
    (heq_of_eq (Bicategory.Strict.comp_id _)) (cell_whiskerRight_id (B := D.hom i j) θ)
  mul_left f g _ _ κ := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _))
    (heq_of_eq (Bicategory.Strict.assoc _ _ _)) (cell_comp_whiskerLeft f.fst g.fst κ)
  right_mul θ g h := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _).symm)
    (heq_of_eq (Bicategory.Strict.assoc _ _ _).symm) (cell_whiskerRight_comp θ g.fst h.fst)
  left_right f _ _ κ h := heq_of_cell rfl rfl (heq_of_eq (Bicategory.Strict.assoc _ _ _))
    (heq_of_eq (Bicategory.Strict.assoc _ _ _)) (cell_whisker_assoc f.fst κ h.fst)

end FurtherProofs.MultifusionClassification
