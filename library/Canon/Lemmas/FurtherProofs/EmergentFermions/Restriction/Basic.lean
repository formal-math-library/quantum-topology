/-
Marked objects of a monoidal bicategory with a class of 1-morphisms form a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# Restrictions of a monoidal bicategory

Let `C` be a monoidal bicategory. A restriction of `C` consists of marks on its objects and of a
class of 1-morphisms between marked objects that contains the structure 1-morphisms and is closed
under composites and tensor products. The marked objects, with these 1-morphisms and all
2-morphisms between them, form a bicategory.

* `FurtherProofs.EmergentFermions.Restriction`: restrictions.
* `FurtherProofs.EmergentFermions.Restriction.Obj`: the bicategory of marked objects.
-/

universe x w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

/-- Marks on the objects of a monoidal bicategory and a class of 1-morphisms between marked objects
that contains the structure 1-morphisms and is closed under composites and tensor products. -/
structure Restriction (MC : MonoidalBicategory M) where
  /-- The marks on an object. -/
  Mark : M → Type x
  /-- The 1-morphisms of the class. -/
  Mem {a b : M} (s : Mark a) (t : Mark b) : ObjectProperty (a ⟶ b)
  id_mem {a : M} (s : Mark a) : Mem s s (𝟙 a)
  comp_mem {a b c : M} {s : Mark a} {t : Mark b} {r : Mark c} {f : a ⟶ b} {g : b ⟶ c} :
    Mem s t f → Mem t r g → Mem s r (f ≫ g)
  /-- The mark of a tensor product. -/
  tensorMark {a b : M} : Mark a → Mark b → Mark (MC.tensorObj a b)
  tensor_mem {a a' b b' : M} {s : Mark a} {s' : Mark a'} {t : Mark b} {t' : Mark b'} {f : a ⟶ a'}
    {g : b ⟶ b'} : Mem s s' f → Mem t t' g →
      Mem (tensorMark s t) (tensorMark s' t') (MC.tensorHom f g)
  assoc_mem {a b c : M} (s : Mark a) (t : Mark b) (r : Mark c) :
    Mem (tensorMark (tensorMark s t) r) (tensorMark s (tensorMark t r)) (MC.assocApp a b c)
  assocInv_mem {a b c : M} (s : Mark a) (t : Mark b) (r : Mark c) :
    Mem (tensorMark s (tensorMark t r)) (tensorMark (tensorMark s t) r) (MC.assocInvApp a b c)
  /-- The mark of the unit. -/
  unitMark : Mark MC.tensorUnit.unit
  left_mem {a : M} (s : Mark a) : Mem (tensorMark unitMark s) s (MC.tensorUnit.lApp a)
  leftInv_mem {a : M} (s : Mark a) :
    Mem s (tensorMark unitMark s) (MC.tensorUnit.leftUnitor.inv.app a)
  right_mem {a : M} (s : Mark a) : Mem (tensorMark s unitMark) s (MC.tensorUnit.rApp a)
  rightInv_mem {a : M} (s : Mark a) :
    Mem s (tensorMark s unitMark) (MC.tensorUnit.rightUnitor.inv.app a)

namespace Restriction

variable {MC : MonoidalBicategory M} (R : Restriction.{x} MC)

/-- The marked objects. -/
structure Obj where
  /-- The object. -/
  obj : M
  /-- Its mark. -/
  mark : R.Mark obj

variable {R}

/-- The 1-morphisms of the class between two marked objects. -/
@[ext]
structure Hom (X Y : R.Obj) where
  /-- The 1-morphism below. -/
  hom : X.obj ⟶ Y.obj
  mem : R.Mem X.mark Y.mark hom

/-- The 2-morphisms between two 1-morphisms of the class. -/
@[ext]
structure Cell {X Y : R.Obj} (f g : Hom X Y) where
  /-- The 2-morphism below. -/
  val : f.hom ⟶ g.hom

instance Hom.category {X Y : R.Obj} : Category (Hom X Y) where
  Hom f g := Cell f g
  id f := ⟨𝟙 f.hom⟩
  comp η θ := ⟨η.val ≫ θ.val⟩
  id_comp η := Cell.ext (Category.id_comp η.val)
  comp_id η := Cell.ext (Category.comp_id η.val)
  assoc η θ ι := Cell.ext (Category.assoc η.val θ.val ι.val)

/-- An invertible 2-morphism below is one of marked objects. -/
def iso {X Y : R.Obj} {f g : Hom X Y} (e : f.hom ≅ g.hom) : f ≅ g :=
  ⟨⟨e.hom⟩, ⟨e.inv⟩, Cell.ext e.hom_inv_id, Cell.ext e.inv_hom_id⟩

instance bicategory : Bicategory R.Obj where
  Hom X Y := Hom X Y
  homCategory _ _ := Hom.category
  id X := ⟨𝟙 X.obj, R.id_mem X.mark⟩
  comp f g := ⟨f.hom ≫ g.hom, R.comp_mem f.mem g.mem⟩
  whiskerLeft f _ _ η := ⟨f.hom ◁ η.val⟩
  whiskerRight η h := ⟨η.val ▷ h.hom⟩
  associator f g h := iso (α_ f.hom g.hom h.hom)
  leftUnitor f := iso (λ_ f.hom)
  rightUnitor f := iso (ρ_ f.hom)
  whiskerLeft_id f g := Cell.ext (Bicategory.whiskerLeft_id f.hom g.hom)
  whiskerLeft_comp f _ _ _ η θ := Cell.ext (Bicategory.whiskerLeft_comp f.hom η.val θ.val)
  id_whiskerLeft η := Cell.ext (Bicategory.id_whiskerLeft η.val)
  comp_whiskerLeft f g _ _ η := Cell.ext (Bicategory.comp_whiskerLeft f.hom g.hom η.val)
  id_whiskerRight f g := Cell.ext (Bicategory.id_whiskerRight f.hom g.hom)
  comp_whiskerRight η θ i := Cell.ext (Bicategory.comp_whiskerRight η.val θ.val i.hom)
  whiskerRight_id η := Cell.ext (Bicategory.whiskerRight_id η.val)
  whiskerRight_comp η g h := Cell.ext (Bicategory.whiskerRight_comp η.val g.hom h.hom)
  whisker_assoc f _ _ η h := Cell.ext (Bicategory.whisker_assoc f.hom η.val h.hom)
  whisker_exchange η θ := Cell.ext (Bicategory.whisker_exchange η.val θ.val)
  pentagon f g h i := Cell.ext (Bicategory.pentagon f.hom g.hom h.hom i.hom)
  triangle f g := Cell.ext (Bicategory.triangle f.hom g.hom)

end Restriction

end FurtherProofs.EmergentFermions
end
