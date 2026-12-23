/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColourSum
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereDrawing

/-!
# The surgery formula for the kink

* `FurtherTheory.GraphHQFT.colourSum_kink`: its sum over the colours is `Δ₋`.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} (φ : FundamentalGroup.Concat X x ≃* G)

/-- The sum over the colours of the kink is the Gauss sum `Δ₋` of the neutral component. -/
theorem colourSum_kink [PivotalCategoryB C] (hS) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) :
    (PlainPresentation.kink φ).toSurgeryPresentation.colourSum
      (P := ColouredXGraph.ofXCobordism S φ (SphereCobordism.xCobordism x))
        (PlainPresentation.kink φ).drawing hS hJ = neutralGaussSum S (J 1) (hJ.mem 1) false := by
  refine (SurgeryPresentation.colourSum_of_degree _ hS hJ (d := fun _ => 1)
    (PlainPresentation.kink φ).linkDegree_eq).trans ?_
  unfold neutralGaussSum
  let : Unique (Fin (PlainPresentation.kink φ (x := x)).toSurgeryPresentation.components) :=
    inferInstanceAs (Unique (Fin 1))
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ fun l => ?_
  exact congrArg₂ (· * ·) (Fintype.prod_unique _)
    (endScalar_graphValue_kink φ (fun i => J _ (l i)) hS _ (hJ.mem 1 _))

end FurtherTheory.GraphHQFT

end
