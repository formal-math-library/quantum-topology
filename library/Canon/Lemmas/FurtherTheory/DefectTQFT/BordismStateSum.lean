import Canon.DefectTQFT.FusionStateSum
import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.Lemmas.FurtherTheory.DefectTQFT.BordismSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours

/-!
# The state sum of a triangulated bordism as a state sum of its complex

For a category of non-zero dimension the state sum of a triangulated bordism is the relative state
sum of the complex of its triangulation, where the weights of the outgoing end are left out instead
of being divided off.

* `FurtherTheory.BordismStateSum.stateSum_eq_relativeStateSum`
* `FurtherTheory.BordismStateSum.stateSum_eq_fusionStateSum`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex DefectTQFT

universe u v₁ u₁

noncomputable section

namespace FurtherTheory.BordismStateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)

/-- **The weights of the outgoing end.**  When the dimension of the category is not zero, the state
sum is the relative state sum of the complex, which leaves them out. -/
theorem stateSum_eq_relativeStateSum (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hD : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    t.stateSum S = relativeStateSum k S Finset.univ
      t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
      (t.toTriangulation.signedOrderings fun s => -t.sign s)
      τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
      τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
      t.outVertex := by
  funext c₂ c₁
  simp only [BordismTriangulation.stateSum, if_pos (And.intro hC hS)]
  exact sum_colouring_eq_stateSumIn t hC hS hD (fun _ _ _ => Module.finBasis k _) _ c₂ c₁

/-- Likewise it is the state sum of the complex without a grading. -/
theorem stateSum_eq_fusionStateSum (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (hD : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    t.stateSum S = fusionStateSum k S (fun _ : Unit => Finset.univ)
      t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => 1)
      (t.toTriangulation.signedOrderings fun s => -t.sign s)
      τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => 1) t.inVertex
      τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => 1) t.outVertex := by
  rw [stateSum_eq_relativeStateSum t hC hS hD,
    fusionStateSum_of_subsingleton hC.1 hS]

end FurtherTheory.BordismStateSum

end
