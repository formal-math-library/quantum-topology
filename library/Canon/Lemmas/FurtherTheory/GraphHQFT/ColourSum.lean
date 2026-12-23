/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.SurgeryTheory

/-!
# The sum over the colours of a surgery link

* `FurtherTheory.GraphHQFT.SurgeryPresentation.colourSum_of_isEmpty`: without link the sum over the
  colours is one value.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.colourSum_of_degree`: the sum for known degrees.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph}
  (D : Q.Drawing φ) (hS : S.IsGRibbon) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
  (hJ : S.grading.IsRepresentativeSet k n J)

/-- Without link the sum over the colours is the value of the graph. -/
theorem colourSum_of_isEmpty (hQ : IsEmpty (Fin Q.components)) :
    Q.colourSum D hS hJ = endScalar k (Q.graphValue D isEmptyElim hS isEmptyElim) := by
  have : Unique (∀ i : Fin Q.components, Fin (n (Q.linkDegree φ D.linkTrack i))) :=
    Pi.uniqueOfIsEmpty _
  rw [colourSum, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr! 2

/-- The sum over the colours for a link whose components have the degrees `d`. -/
theorem colourSum_of_degree {d : Fin Q.components → G}
    (h : ∀ i, Q.linkDegree φ D.linkTrack i = d i) :
    Q.colourSum D hS hJ =
      ∑ l : ∀ i, Fin (n (d i)), (∏ i, PivotalCategoryB.scalarDim k (J _ (l i))) *
        endScalar k (Q.graphValue D (fun i => J _ (l i)) hS fun i =>
          (congrArg (S.grading.component · _) (h i)).mpr (hJ.mem _ (l i))) := by
  obtain rfl := funext h
  rfl

end FurtherTheory.GraphHQFT.SurgeryPresentation
