/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.TensorCat.GRibbon

/-!
# Graded lines with the trivial action

## Main definitions

* `FurtherTheory.GraphHQFT.lines`: the one-dimensional spaces labelled by a commutative group,
  graded by a homomorphism, with the trivial action and braiding.
* `FurtherTheory.GraphHQFT.pointEquiv`: the fundamental group of a one-point space.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {A G : Type} [CommGroup A] [CommGroup G]

/-- The lines labelled by a commutative group, graded by a homomorphism, as a braided crossed
category with the trivial action and braiding. -/
def lines (d : A →* G) : BraidedGCrossed ℚ G (PointedSkel ℚ A) :=
  PointedSkel.crossed d 1 (fun _ _ => 1) (by simp) (by simp [mul_comm]) (by simp) (by simp)
    (by simp)

variable (d : A →* G)

theorem lines_unitIso_hom_val (X : PointedSkel ℚ A) :
    ((lines d).action.unitIso.hom.app X).1 = 1 := by
  have h := congrArg Subtype.val ((lines d).action.map_unitIso_hom_app X)
  rw [NatTrans.comp_app, PointedSkel.comp_val, GroupAction.congrIso_hom_app,
    PointedSkel.eqToHom_val] at h
  exact h.trans (mul_one _)

theorem lines_unitIso_inv_val (X : PointedSkel ℚ A) :
    ((lines d).action.unitIso.inv.app X).1 = 1 := by
  have h := congrArg Subtype.val ((lines d).action.unitIso.inv_hom_id_app X)
  rwa [PointedSkel.comp_val, lines_unitIso_hom_val, mul_one] at h

variable {d} in
/-- An isomorphism that is the inverse of another one up to the unit of the action has the inverse
scalar. -/
theorem mul_hom_eq_one {Y Z : PointedSkel ℚ A} {g : Y ≅ Z} {e : Z ≅ ((lines d).action.F 1).obj Y}
    (hg : e ≪≫ (lines d).action.unitIso.app Y = g.symm) : e.hom.1 * g.hom.1 = 1 := by
  have h₁ : e.hom.1 * 1 = g.inv.1 := by
    rw [← lines_unitIso_hom_val d Y]
    exact congrArg (fun e => e.hom.1) hg
  rw [← mul_one e.hom.1, h₁]
  exact congrArg Subtype.val g.inv_hom_id

/-- The fundamental group of a one-point space is trivial. -/
def pointEquiv : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1} where
  toFun _ := 1
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  map_mul' _ _ := rfl

end FurtherTheory.GraphHQFT
