/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.CrossedRibbon.ChargedLines
import Canon.Lemmas.TensorCat.PointedSkelRigid
import Canon.Topology.EilenbergMacLane.Pointed

/-!
# The point as a target

A point is a `K(1, 1)` space, over which the lines with an integral charge are coloured by a crossed
category.

## Main definitions

* `FurtherTheory.GraphHQFT.pointTarget`: the point as an Eilenberg–MacLane space.
* `FurtherTheory.GraphHQFT.pointLines`: the lines over a point.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The fundamental group of a point. -/
abbrev PointGroup : Type :=
  FundamentalGroup.Concat PUnit.{1} PUnit.unit

/-- The point as an Eilenberg–MacLane space. -/
def pointTarget : PointedEilenbergMacLaneOne PointGroup PUnit.{1} PUnit.unit where
  isEilenbergMacLaneOne := ⟨inferInstance, fun _ => ⟨⟨
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩, fun _ _ => ⟨fun a b =>
    Quotient.inductionOn₂ a b fun _ _ => congrArg _ (Subtype.ext (ContinuousMap.ext fun _ =>
      Subsingleton.elim _ _))⟩⟩⟩
  fundamentalGroupEquiv := .refl _

/-- The lines over a point. -/
abbrev pointLines : BraidedGCrossed ℚ PointGroup
    (PointedSkel ℚ (PointGroup × Multiplicative ℤ)) :=
  FurtherTheory.CrossedRibbon.chargedLines ℚ _ 1

/-- The unit line is not zero. -/
theorem id_pointLines_ne_zero :
    𝟙 (𝟙_ (PointedSkel ℚ (PointGroup × Multiplicative ℤ))) ≠ 0 := fun h =>
  one_ne_zero (α := ℚ) (congrArg Subtype.val h)

end FurtherTheory.GraphHQFT

end
