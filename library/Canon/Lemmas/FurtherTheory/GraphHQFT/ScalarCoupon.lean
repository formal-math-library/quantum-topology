/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereCouponGraph

/-!
# A coupon without arcs, coloured by a scalar

## Main definitions

* `FurtherTheory.GraphHQFT.scalarCoupon`: a coupon without arcs in the sphere, coloured by a scalar.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The action of the group commutes with scalars. -/
theorem smul_id_comp_action (S : BraidedGCrossed k G C) (c : k) (a : G)
    (e : 𝟙_ C ⟶ (S.action.F a).obj (𝟙_ C)) :
    (c • 𝟙 (𝟙_ C)) ≫ e = e ≫ (S.action.F a).map (c • 𝟙 (𝟙_ C)) := by
  rw [S.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

variable [RightRigidCategory C]

/-- A coupon without arcs in the sphere, coloured by a scalar. -/
def scalarCoupon (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) (c : k) :
    ColouredXGraph S φ where
  toXGraph := sphereCouponGraph x
  colouring :=
    { colour := fun {_ r} _ => r.elim0
      colour_mem := fun {_ r} _ => r.elim0
      iso := fun {_ _ r} _ _ _ _ _ _ => r.elim0
      iso_refl := fun {_ r} _ => r.elim0
      iso_trans := fun {_ _ _ r} _ _ _ _ _ _ _ => r.elim0
      hom := fun _ => c • 𝟙 (𝟙_ C)
      hom_natural := fun _ _ _ _ a _ => smul_id_comp_action S c a _ }

/-- The sphere is closed. -/
theorem boundary_scalarCoupon (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (c : k) : (𝓡∂ (2 + 1)).boundary (scalarCoupon S φ c).space.W = ∅ :=
  roundLoop.boundary_eq_empty

end FurtherTheory.GraphHQFT

end
