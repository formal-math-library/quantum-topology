/-
The full sub-2-category on a family of objects.
-/
import Canon.Lemmas.ShortProofs.WeakEquivalence.ArrowGray

/-!
# Full sub-2-categories

A family of objects of a linear strict 2-category spans a full sub-2-category.  Its inclusion is a
weak equivalence exactly when the family generates.

## Main results

* `FurtherNotions.FusionTwo.isWeakEquivalence_inclusion_iff`: the criterion.
-/

universe u

open CategoryTheory Bicategory HigherFusion

namespace FurtherNotions.FusionTwo

variable {k : Type} [Field k] {B : LinearTwoCat.{0, u} k} {α : Type u}

/-- The members of a family of objects. -/
structure Member (p : α → B) : Type u where
  /-- The index. -/
  index : α

variable (p : α → B)

namespace Member

variable {p}

/-- The object of a member. -/
abbrev obj (a : Member p) : B := p a.index

instance : Bicategory.{u, u} (Member p) where
  Hom a b := a.obj ⟶ b.obj
  id a := 𝟙 a.obj
  comp f g := f ≫ g
  homCategory a b := inferInstanceAs (Category (a.obj ⟶ b.obj))
  whiskerLeft {a b c} f _ _ η := Bicategory.whiskerLeft (a := a.obj) (b := b.obj) (c := c.obj) f η
  whiskerRight {a b c} _ _ η g :=
    Bicategory.whiskerRight (a := a.obj) (b := b.obj) (c := c.obj) η g
  associator {a b c d} f g h :=
    Bicategory.associator (a := a.obj) (b := b.obj) (c := c.obj) (d := d.obj) f g h
  leftUnitor {a b} f := Bicategory.leftUnitor (a := a.obj) (b := b.obj) f
  rightUnitor {a b} f := Bicategory.rightUnitor (a := a.obj) (b := b.obj) f
  whiskerLeft_id _ _ := Bicategory.whiskerLeft_id _ _
  whiskerLeft_comp _ _ _ _ _ _ := Bicategory.whiskerLeft_comp _ _ _
  id_whiskerLeft _ := Bicategory.id_whiskerLeft _
  comp_whiskerLeft _ _ _ _ _ := Bicategory.comp_whiskerLeft _ _ _
  id_whiskerRight _ _ := Bicategory.id_whiskerRight _ _
  comp_whiskerRight _ _ _ := Bicategory.comp_whiskerRight _ _ _
  whiskerRight_id _ := Bicategory.whiskerRight_id _
  whiskerRight_comp _ _ _ := Bicategory.whiskerRight_comp _ _ _
  whisker_assoc _ _ _ _ _ := Bicategory.whisker_assoc _ _ _
  whisker_exchange _ _ := Bicategory.whisker_exchange _ _
  pentagon _ _ _ _ := Bicategory.pentagon _ _ _ _
  triangle _ _ := Bicategory.triangle _ _

instance : Bicategory.Strict (Member p) where
  id_comp {a b} f := Strict.id_comp (B := B.Obj) (a := a.obj) (b := b.obj) f
  comp_id {a b} f := Strict.comp_id (B := B.Obj) (a := a.obj) (b := b.obj) f
  assoc {a b c d} f g h :=
    Strict.assoc (B := B.Obj) (a := a.obj) (b := b.obj) (c := c.obj) (d := d.obj) f g h
  leftUnitor_eqToIso {a b} f := Strict.leftUnitor_eqToIso (B := B.Obj) (a := a.obj) (b := b.obj) f
  rightUnitor_eqToIso {a b} f :=
    Strict.rightUnitor_eqToIso (B := B.Obj) (a := a.obj) (b := b.obj) f
  associator_eqToIso {a b c d} f g h :=
    Strict.associator_eqToIso (B := B.Obj) (a := a.obj) (b := b.obj) (c := c.obj) (d := d.obj) f g h

instance (a b : Member p) : Preadditive (a ⟶ b) := inferInstanceAs (Preadditive (a.obj ⟶ b.obj))

instance (a b : Member p) : Linear k (a ⟶ b) := inferInstanceAs (Linear k (a.obj ⟶ b.obj))

instance : LocallyLinear k (Member p) where
  homFinite a b := LocallyLinear.homFinite a.obj b.obj
  whiskerLeft_add {a b c} f _ _ η θ :=
    LocallyLinear.whiskerLeft_add (k := k) (x := a.obj) (y := b.obj) (z := c.obj) f η θ
  whiskerLeft_smul {a b c} f _ _ r η :=
    LocallyLinear.whiskerLeft_smul (x := a.obj) (y := b.obj) (z := c.obj) f r η
  add_whiskerRight {a b c} _ _ η θ h :=
    LocallyLinear.add_whiskerRight (k := k) (x := a.obj) (y := b.obj) (z := c.obj) η θ h
  smul_whiskerRight {a b c} _ _ r η h :=
    LocallyLinear.smul_whiskerRight (x := a.obj) (y := b.obj) (z := c.obj) r η h

end Member

/-- The full sub-2-category on a family of objects. -/
abbrev fullSub : LinearTwoCat.{0, u} k where
  Obj := Member p

/-- The inclusion of the full sub-2-category. -/
def inclusion : LinearTwoFun (fullSub p) B Member.obj where
  map a b := 𝟭 (a.obj ⟶ b.obj)
  linear a b := ⟨inferInstanceAs (𝟭 (a.obj ⟶ b.obj)).Additive,
    inferInstanceAs ((𝟭 (a.obj ⟶ b.obj)).Linear k)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The inclusion of a full sub-2-category is a weak equivalence exactly when its objects
generate.** -/
theorem isWeakEquivalence_inclusion_iff :
    (ShortProofs.WeakEquivalence.arrowMap (inclusion p)).IsWeakEquivalence ↔ B.Generates p := by
  refine (ShortProofs.WeakEquivalence.isWeakEquivalence_arrowMap (inclusion p)).trans
    ⟨fun h y => ?_, fun h => ⟨fun a b => inferInstanceAs (𝟭 (a.obj ⟶ b.obj)).IsEquivalence,
      fun y => ?_⟩⟩
  · obtain ⟨n, a, f⟩ := h.2 y
    exact ⟨n, fun i => (a i).index, f⟩
  · obtain ⟨n, a, f⟩ := h y
    exact ⟨n, fun i => ⟨a i⟩, f⟩

end FurtherNotions.FusionTwo
