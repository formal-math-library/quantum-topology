/-
What is left of the theorems on the sl2 current action once the weighted cubes are equivalent.
-/
import Canon.Lemmas.Khovanov.AnnularPlanarEquiv

/-!
# The action of `sl₂(∧)` on the homology of annular diagrams, with the weights of the path

The alternating sums along the path are annular weights of every annular code, so the action
exists for each, its weights are the annular degrees, and an equivalence of the weighted cubes of
two codes gives an equivariant isomorphism.

## Main results

* `KhovanovB.annularAction_properties`, `KhovanovB.annularWeight_properties`.
* `KhovanovB.exists_equivariant_linearEquiv_of_planarEquiv`,
  `KhovanovB.nonempty_skhWeightPiece_linearEquiv_of_planarEquiv`.
-/

namespace KhovanovB

open Diagram CircleWeight Cancellation WeightedCube

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The operators super-commute with the sutured differential and induce an action. -/
theorem annularAction_properties (A : AnnularPD) (o : A.toPD.Orientation) :
    (∀ a : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ),
        evenOperator ℂ A a.1 * annularDifferential ℂ A =
          annularDifferential ℂ A * evenOperator ℂ A a.1) ∧
      (∀ P : Module.End ℂ (EnhancedState A.toPD → ℂ),
        (P = raiseOperator A ∨ P = lowerOperator A ∨
          P = evenOperator ℂ A !![0, 1; 0, 0] * lowerOperator A -
            lowerOperator A * evenOperator ℂ A !![0, 1; 0, 0]) →
        P * annularDifferential ℂ A = -(annularDifferential ℂ A * P)) ∧
      ∃ ρ, IsAnnularAction A o ρ := by
  refine ⟨fun a => ?_, ?_, exists_isAnnularAction (isAnnularWeight_arcSign A) o⟩
  · have h := currentOperator_comm_even (isAnnularWeight_arcSign A) (a, 0)
      (by simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart])
    simpa [currentOperator, slMatrix] using h
  · intro P hP
    obtain ⟨b, rfl⟩ : ∃ b, P = currentOperator A (0, b) := by
      rcases hP with rfl | rfl | rfl
      · exact ⟨⟨!![0, 1; 0, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩,
          by simp [currentOperator, slEntry, slMatrix]⟩
      · exact ⟨⟨!![0, 0; 1, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩,
          by simp [currentOperator, slEntry, slMatrix]⟩
      · exact ⟨⟨!![1, 0; 0, -1], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩,
          by simp [currentOperator, slEntry, slMatrix, middleOperator]⟩
    exact currentOperator_comm_odd (isAnnularWeight_arcSign A) (0, b)
      (by simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart])

/-- The weights of `h` in the action are the annular degrees. -/
theorem annularWeight_properties (A : AnnularPD) (o : A.toPD.Orientation) :
    (∃ ρ, IsAnnularAction A o ρ) ∧ DirectSum.IsInternal (skhWeightPiece ℂ A) ∧
      ∀ ρ, IsAnnularAction A o ρ →
        ∀ h : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ), h.1 = !![1, 0; 0, -1] →
          (∀ k : ℤ, Module.End.eigenspace (ρ (h, 0)) (k : ℂ) = skhWeightPiece ℂ A k) ∧
            (⨆ k : ℤ, Module.End.eigenspace (ρ (h, 0)) (k : ℂ)) = ⊤ ∧
            ∀ μ : ℂ, Module.End.HasEigenvalue (ρ (h, 0)) μ → ∃ k : ℤ, μ = k :=
  ⟨exists_isAnnularAction (isAnnularWeight_arcSign A) o, isInternal_skhWeightPiece A ℂ,
    fun _ hρ h hh => (eigenspace_h_eq_skhWeightPiece (isAnnularWeight_arcSign A) o hρ h hh).2⟩

variable {A A' : AnnularPD} {o : A.toPD.Orientation} {o' : A'.toPD.Orientation}

/-- An equivalence of the weighted cubes gives an equivariant isomorphism of homologies. -/
theorem exists_equivariant_linearEquiv_of_planarEquiv
    (h : PlanarEquiv ℂ A.toPD A.arcSign (heightShift A.toPD o) (degreeShift A.toPD o) A'.toPD
      A'.arcSign (heightShift A'.toPD o') (degreeShift A'.toPD o'))
    {ρ : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ A)}
    {ρ' : SlTwoWedge →ₗ[ℂ] Module.End ℂ (SKh ℂ A')}
    (hρ : IsAnnularAction A o ρ) (hρ' : IsAnnularAction A' o' ρ') :
    ∃ e : SKh ℂ A ≃ₗ[ℂ] SKh ℂ A',
      (∀ i j k : ℤ, (skhPiece ℂ A o i j k).map e.toLinearMap = skhPiece ℂ A' o' i j k) ∧
        ∀ x v, e (ρ x v) = ρ' x (e v) :=
  exists_equivariant_linearEquiv (isAnnularWeight_arcSign A) (isAnnularWeight_arcSign A')
    (homologyEquivOver_annularOperators (isAnnularWeight_arcSign A) (isAnnularWeight_arcSign A')
      o o' h) hρ hρ'

/-- An equivalence of the weighted cubes gives isomorphisms of the parts of one annular degree. -/
theorem nonempty_skhWeightPiece_linearEquiv_of_planarEquiv
    (h : PlanarEquiv ℂ A.toPD A.arcSign (heightShift A.toPD o) (degreeShift A.toPD o) A'.toPD
      A'.arcSign (heightShift A'.toPD o') (degreeShift A'.toPD o')) (k : ℤ) :
    Nonempty (skhWeightPiece ℂ A k ≃ₗ[ℂ] skhWeightPiece ℂ A' k) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_skhPiece_of_planarEquiv (isAnnularWeight_arcSign A)
    (isAnnularWeight_arcSign A') o o' h
  exact ⟨e.ofSubmodules _ _ (map_skhWeightPiece_of_map_skhPiece e he k)⟩

end KhovanovB
