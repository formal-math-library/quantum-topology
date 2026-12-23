/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColourSum
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereDrawing

/-!
# The surgery formula for the sphere

* `FurtherTheory.GraphHQFT.colourSum_sphere`: the sum over the colours is `1`.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- The sum over the colours of the presentation of the sphere is one. -/
theorem colourSum_sphere (hS) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) :
    (PlainPresentation.sphere φ).toSurgeryPresentation.colourSum
      (P := .ofXCobordism S φ (SphereCobordism.xCobordism x)) (PlainPresentation.sphere φ).drawing
        hS hJ = 1 :=
  (SurgeryPresentation.colourSum_of_isEmpty _ hS hJ (inferInstanceAs (IsEmpty (Fin 0)))).trans
    ((endScalar_graphValue_sphere φ _ _ _).trans (scalarDim_unit_of_isRepresentativeSet hJ))

end FurtherTheory.GraphHQFT

end
