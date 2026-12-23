import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Lines with a parity

The groupoid of lines with a parity has the elements of `ℤ/2` as objects and again `ℤ/2` as the
automorphisms of each, written additively.  The sum makes it a braided monoidal category with
trivial braiding in which every line is its own dual, and the parity is a twist that is not
trivial on the odd line.

## Main definitions

* `HigherFusion.ParityLine`: the category, with its monoidal structure, braiding and duals.
* `HigherFusion.ParityLine.twist`: the parity as an automorphism of the identity functor.

## Main results

* `HigherFusion.ParityLine.isRibbon_twist`: the parity is a ribbon structure.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace HigherFusion

/-- A line with a parity. -/
structure ParityLine where
  /-- The parity. -/
  deg : ZMod 2

namespace ParityLine

/-- The morphisms: signs between lines of equal parity. -/
instance category : SmallCategory ParityLine where
  Hom x y := {_l : ZMod 2 // x.deg = y.deg}
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.1 + g.1, f.2.trans g.2⟩
  id_comp f := Subtype.ext (zero_add f.1)
  comp_id f := Subtype.ext (add_zero f.1)
  assoc f g h := Subtype.ext (add_assoc f.1 g.1 h.1)

/-- The isomorphism of lines of equal parity with a given sign. -/
def isoMk {x y : ParityLine} (l : ZMod 2) (h : x.deg = y.deg) : x ≅ y where
  hom := ⟨l, h⟩
  inv := ⟨-l, h.symm⟩
  hom_inv_id := Subtype.ext (add_neg_cancel l)
  inv_hom_id := Subtype.ext (neg_add_cancel l)

/-- Morphisms with the same sign are equal. -/
theorem hom_ext {x y : ParityLine} {f g : x ⟶ y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- The sum of parities is the tensor product. -/
instance : MonoidalCategoryStruct ParityLine where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x _ _ f := ⟨f.1, congrArg (x.deg + ·) f.2⟩
  whiskerRight f y := ⟨f.1, congrArg (· + y.deg) f.2⟩
  tensorHom f g := ⟨f.1 + g.1, congrArg₂ (· + ·) f.2 g.2⟩
  tensorUnit := ⟨0⟩
  associator _ _ _ := isoMk 0 (add_assoc _ _ _)
  leftUnitor _ := isoMk 0 (zero_add _)
  rightUnitor _ := isoMk 0 (add_zero _)

/-- The lines form a monoidal category. -/
instance monoidal : MonoidalCategory ParityLine where
  tensorHom_def f g := hom_ext rfl
  id_tensorHom_id _ _ := hom_ext (add_zero (0 : ZMod 2))
  tensorHom_comp_tensorHom f f' g g' := hom_ext (add_add_add_comm f.1 f'.1 g.1 g'.1)
  whiskerLeft_id _ _ := hom_ext rfl
  id_whiskerRight _ _ := hom_ext rfl
  associator_naturality f g h := hom_ext
    (show f.1 + g.1 + h.1 + 0 = 0 + (f.1 + (g.1 + h.1)) by abel)
  leftUnitor_naturality f := hom_ext (add_comm f.1 0)
  rightUnitor_naturality f := hom_ext (add_comm f.1 0)
  pentagon _ _ _ _ := hom_ext (show (0 : ZMod 2) + (0 + 0) = 0 + 0 by abel)
  triangle _ _ := hom_ext (show (0 : ZMod 2) + 0 = 0 by abel)

/-- The braiding is trivial. -/
instance braided : BraidedCategory ParityLine where
  braiding _ _ := isoMk 0 (add_comm _ _)
  braiding_naturality_right _ _ _ f := hom_ext (add_comm f.1 0)
  braiding_naturality_left f _ := hom_ext (add_comm f.1 0)
  hexagon_forward _ _ _ := hom_ext rfl
  hexagon_reverse _ _ _ := hom_ext (show (-0 : ZMod 2) + (0 + -0) = 0 + (-0 + 0) by abel)

/-- Every line is its own dual. -/
instance (x : ParityLine) : ExactPairing x x where
  coevaluation' := (isoMk 0 (show (0 : ZMod 2) = x.deg + x.deg from
    (CharTwo.add_self_eq_zero x.deg).symm)).hom
  evaluation' := (isoMk 0 (show x.deg + x.deg = (0 : ZMod 2) from
    CharTwo.add_self_eq_zero x.deg)).hom
  coevaluation_evaluation' := hom_ext rfl
  evaluation_coevaluation' := hom_ext rfl

/-- Right duals. -/
instance : RightRigidCategory ParityLine where
  rightDual x := { rightDual := x }

/-- The braiding being symmetric, right duals are left duals. -/
instance rigid : RigidCategory ParityLine :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The twist: the sign of the parity. -/
def twist : 𝟭 ParityLine ≅ 𝟭 ParityLine :=
  NatIso.ofComponents (fun x => isoMk x.deg rfl) fun {_ y} f =>
    hom_ext ((add_comm f.1 y.deg).trans (congrArg (fun d => d + f.1) f.2.symm))

/-- **The parity is a ribbon structure.** -/
theorem isRibbon_twist : TensorCat.IsRibbon twist := by
  refine ⟨fun x y => hom_ext ?_, fun x => hom_ext ?_⟩
  · change x.deg + y.deg = 0 + (0 + (x.deg + y.deg))
    abel
  · change (-0 : ZMod 2) + (0 + (x.deg + (-0 + (0 + 0)))) = x.deg
    abel

end ParityLine

end HigherFusion

end
