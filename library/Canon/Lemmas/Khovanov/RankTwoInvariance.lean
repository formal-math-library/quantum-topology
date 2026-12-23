/-
The graded complex of a rank two Frobenius system along chains of Reidemeister moves.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Homology.GradedMatrixComplexIso
import Canon.Lemmas.Khovanov.RankTwoEnhanced
import Canon.Lemmas.Khovanov.RankTwoHomology
import Canon.Lemmas.Khovanov.RankTwoMoves

/-!
# Homotopy invariance of the rank two complex

The complex `KhovanovB.rankTwoGradedComplex` is the complex of the matrix of the cube on all
enhanced states, with the height lowered by the number of negative crossings, and this matrix is
the normalized cube of labelled states up to signs.  Hence two oriented codes joined by a chain
of relabellings and Reidemeister moves through planar codes have homotopy equivalent complexes.

## Main results

* `KhovanovB.RankTwo.nonempty_isoMatrixComplex`: the complex as the complex of one matrix.
* `KhovanovB.RankTwo.nonempty_homotopyEquiv_of_planarChain`: homotopy invariance.
-/

universe u w

open CategoryTheory

namespace KhovanovB

namespace RankTwo

open Diagram Diagram.PD

variable {R : Type u} [CommRing R] {h t : R} {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R]
  {𝒜 : ℤ → τ} [GradedRing 𝒜] {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
  {σ : D.State → D.Crossing → ℤ} {σ' : D'.State → D'.Crossing → ℤ}

/-- The place and the quantum degree of an enhanced state in the complex of an oriented code. -/
noncomputable def stateGrading (D : PD) (o : D.Orientation) (x : EnhancedState D) : ℤ × ℤ :=
  (x.height + heightShift ⟨D, o⟩, rankTwoDegree D o x)

/-- The matrix of the cube on enhanced states is homogeneous of height one. -/
theorem isHomogeneous_rankTwoIncidence (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (o : D.Orientation)
    (hσ : IsSignAssignment D σ) :
    GradedMatrix.IsHomogeneous 𝒜 (stateGrading D o) (stateGrading D o) 1
      (Matrix.of (rankTwoIncidence h t D σ hσ)) := fun x y =>
  ⟨rankTwoIncidence_mem 𝒜 hh ht hσ o x y, fun hne => by
    have := height_of_rankTwoIncidence_ne_zero h t (hσ := hσ) hne
    simp only [stateGrading]
    omega⟩

/-- The complex of graded modules of an oriented code is the complex of the matrix of the cube on
all enhanced states. -/
theorem nonempty_isoMatrixComplex (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (o : D.Orientation)
    (hσ : IsSignAssignment D σ) :
    Nonempty (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ ≅
      GradedMatrix.complex 𝒜 (stateGrading D o) (Matrix.of (rankTwoIncidence h t D σ hσ))
        (isHomogeneous_rankTwoIncidence hh ht o hσ) (rankTwoMatrix_mul_self h t σ hσ)) :=
  ⟨GradedMatrix.ofIsoComplex (isHomogeneous_rankTwoIncidence hh ht o hσ)
    (rankTwoMatrix_mul_self h t σ hσ)
    (fun i => {x : EnhancedState D // x.height =
      i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card})
    (fun i => Equiv.subtypeEquivRight fun x => by
      show x.height = i + _ ↔ x.height + -((Finset.univ.filter fun c : Fin D.numCrossings =>
        D.sign o c = -1).card : ℤ) = i
      omega)
    (fun _ x => rankTwoDegree D o x.1) (fun _ _ => rfl) _ (fun _ _ => rfl)
    fun _ => GradedModuleCatB.hom_ext_apply fun f =>
      vecMul_vecMul_rankTwoIncidence h t hσ (by ring) f⟩

/-- The matrix of the cube on enhanced states is homotopy equivalent to the normalized cube of
labelled states of the same code. -/
theorem isHomotopyEquivalent_cubeMatrix (o : D.Orientation) (hσ : IsSignAssignment D σ) :
    GradedMatrix.IsHomotopyEquivalent 𝒜 (stateGrading D o)
      (Matrix.of (rankTwoIncidence h t D σ hσ))
      (cubeGrading D (heightShift ⟨D, o⟩) (degreeShift ⟨D, o⟩))
      (cubeMatrix D (rankTwoMulCoeff h t) (rankTwoComulCoeff h t)) := by
  obtain ⟨ε, hε, key⟩ := exists_sign_equivSigma D.isPlanar (rankTwoMulCoeff h t)
    (rankTwoComulCoeff h t) (rankTwoEdgeCoeff h t D) (fun _ _ _ => rfl) σ hσ
  refine GradedMatrix.IsHomotopyEquivalent.of_reindex (EnhancedState.equivSigma D).symm
    (fun x => Cancellation.signUnit R (ε x) (hε x))
    (fun x => (GradedMatrix.signUnit_mem (ε x) (hε x)).1)
    (fun x => (GradedMatrix.signUnit_mem (ε x) (hε x)).2) (fun x => ?_) fun x y => ?_
  · exact gr_equivSigma (heightShift ⟨D, o⟩) (degreeShift ⟨D, o⟩) x
  · rw [cubeMatrix_apply]
    exact key x y

/-- **Homotopy invariance.**  Two oriented codes joined by relabellings and oriented Reidemeister
moves through planar codes have homotopy equivalent complexes of graded modules, whatever the
signs. -/
theorem nonempty_homotopyEquiv_of_planarChain (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D' σ')
    (hchain : PlanarChain (⟨D, o⟩ : Σ E : PD, E.Orientation) ⟨D', o'⟩) :
    Nonempty (HomotopyEquiv (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ)
      (rankTwoGradedComplex h t 𝒜 hh ht D' o' σ' hσ')) := by
  classical
  obtain ⟨φ⟩ := nonempty_isoMatrixComplex (𝒜 := 𝒜) hh ht o hσ
  obtain ⟨φ'⟩ := nonempty_isoMatrixComplex (𝒜 := 𝒜) hh ht o' hσ'
  refine GradedMatrix.nonempty_homotopyEquiv_of ?_ φ φ'
  have hmid := isHomotopyEquivalent_of_planarChain (𝒜 := 𝒜) hh ht
    (m := rankTwoMulCoeff h t) (Δ := rankTwoComulCoeff h t) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    hchain
  exact ((isHomotopyEquivalent_cubeMatrix o hσ).trans hmid).trans
    (isHomotopyEquivalent_cubeMatrix o' hσ').symm

end RankTwo

end KhovanovB
