/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColourSum
import Canon.Lemmas.FurtherTheory.GraphHQFT.ScalarCoupon
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereCoupon
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The value of a coupon without arcs

* `FurtherTheory.GraphHQFT.graphValue_scalarCoupon`: a coupon without arcs in space has its colour
  as value.
* `FurtherTheory.GraphHQFT.colourSum_scalarCoupon`: so has the surgery formula.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (c : k)

/-- A coupon without arcs has its colour as value. -/
theorem graphValue_scalarCoupon (V : Fin (sphereCouponPresentation x).components → C) (hS hV) :
    (sphereCouponPresentation x).graphValue (P := scalarCoupon S φ c) (sphereCouponDrawing x φ)
      V hS hV = c • 𝟙 (𝟙_ C) := by
  have h (f : 𝟙_ C ⟶ 𝟙_ C) : PivotalCategoryB.leftTrace f = f := by
    rw [PivotalCategoryB.leftTrace_unit, PivotalCategoryB.dim_unit, Category.id_comp]
  refine (h _).trans ?_
  change 𝟙 (𝟙_ C) ≫ ((λ_ (𝟙_ C)).inv ≫ ((𝟙 (𝟙_ C) ≫ (c • 𝟙 (𝟙_ C)) ≫ 𝟙 (𝟙_ C)) ⊗ₘ 𝟙 (𝟙_ C)) ≫
    (λ_ (𝟙_ C)).hom) ≫ 𝟙 (𝟙_ C) ≫ 𝟙 (𝟙_ C) = _
  simp [unitors_equal, unitors_inv_equal]

/-- The surgery formula for a coupon without arcs gives its scalar. -/
theorem colourSum_scalarCoupon (hS) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) :
    (sphereCouponPresentation x).colourSum (P := scalarCoupon S φ c) (sphereCouponDrawing x φ) hS
      hJ = c := by
  obtain ⟨i, h⟩ := hJ.unit_mem
  have hi := hJ.end_scalar 1 i
  rw [h] at hi
  exact (SurgeryPresentation.colourSum_of_isEmpty _ hS hJ (inferInstanceAs (IsEmpty (Fin 0)))).trans
    ((congrArg (endScalar k) (graphValue_scalarCoupon φ c _ _ _)).trans
      (endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hi) c))

end FurtherTheory.GraphHQFT

end
