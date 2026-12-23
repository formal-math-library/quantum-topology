/-
The moment matrix of the cap for `SL₃` and the brackets with it.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.AdjugateTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Cap

/-!
# The moment matrix of the cap

The moment map of `SL₃` times the slice is `g M g⁻¹`, where `M` is the matrix of the slice point,
so the two parameters are a quarter of the trace of its square and a third of the trace of its
cube, and the comoments move the entries of the group by left translation.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.dualVector i j`: the dual of the entry `(i, j)`.
* `GarsideBaxter.MooreTachikawa.SlThree.capMomentMatrix Z`: the moment map as a matrix.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.IsCapCoordinates.capMomentMatrix_eq`: it is `g M g⁻¹`.
* `GarsideBaxter.MooreTachikawa.SlThree.IsCapCoordinates.trace_sq`,
  `GarsideBaxter.MooreTachikawa.SlThree.IsCapCoordinates.trace_cube`: the parameters.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup Matrix RightComodule
open SlThree (Lie mat mat_injective mat_lie trace_mat)
open HopfAlgebra.SpecialLinearFunctions (entry generic)

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The tangent vectors dual to the traceless entries exist. -/
theorem exists_dualVector (i j : Fin 3) :
    ∃ ξ, mat ξ = Matrix.single j i 1 - (if i = j then 3⁻¹ else 0 : ℂ) • 1 :=
  SpecialLinearFunctions.exists_tangent (k := ℂ) (n := 3) (by
    split_ifs with h
    · subst h
      simp [Matrix.trace_single_eq_same]
    · simp [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h)])

/-- A trace zero tangent vector that pairs with a matrix to its traceless entry `(i, j)`. -/
def dualVector (i j : Fin 3) : Lie :=
  (exists_dualVector i j).choose

/-- The matrix of a dual vector. -/
theorem mat_dualVector (i j : Fin 3) :
    mat (dualVector i j) = Matrix.single j i 1 - (if i = j then 3⁻¹ else 0 : ℂ) • 1 :=
  (exists_dualVector i j).choose_spec

/-- The pairing with a dual vector is a traceless entry. -/
theorem trace_mul_dualVector (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (A * mat (dualVector i j)).trace = A i j - (if i = j then 3⁻¹ else 0 : ℂ) * A.trace := by
  rw [mat_dualVector]
  split_ifs <;> simp [Matrix.mul_sub, Matrix.trace_mul_single]

/-- A tangent vector in the dual vectors. -/
theorem eq_sum_dualVector (ξ : Lie) : ξ = ∑ i, ∑ j, mat ξ j i • dualVector i j := by
  have h22 : mat ξ 2 2 = -(mat ξ 0 0 + mat ξ 1 1) := by linear_combination trace_mat ξ
  refine mat_injective (Matrix.ext fun a b ↦ ?_)
  rw [map_sum]
  simp only [map_sum, map_smul]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [mat_dualVector]
  fin_cases a <;> fin_cases b <;> simp [h22] <;> ring

/-- The moment map as a traceless matrix of functions. -/
def capMomentMatrix (Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3) :
    Matrix (Fin 3) (Fin 3) Z.carrier :=
  Matrix.of fun i j ↦ (Z.action ()).comoment (dualVector i j)

variable {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 3}
  (ε : Z.carrier ≃ₐ[ℂ] CapFunctions)

/-- A function on the group as a function on the cap. -/
def baseMap : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] Z.carrier :=
  ε.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℂ (specialLinear 3).functions CapFunctions)

/-- The entries of the group as functions on the cap. -/
def groupMatrix : Matrix (Fin 3) (Fin 3) Z.carrier :=
  (baseMap ε).mapMatrix (generic ℂ 3)

/-- The matrix of the slice point as functions on the cap. -/
def capSliceMatrix : Matrix (Fin 3) (Fin 3) Z.carrier :=
  !![0, 1, 0; ε.symm (MvPolynomial.X 0), 0, 1;
    ε.symm (MvPolynomial.X 1), ε.symm (MvPolynomial.X 0), 0]

/-- The entries of the group have determinant one. -/
theorem det_groupMatrix : (groupMatrix ε).det = 1 := by
  rw [groupMatrix, ← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one]

/-- The adjugate is the inverse of the entries of the group. -/
theorem adjugate_mul_groupMatrix : (groupMatrix ε).adjugate * groupMatrix ε = 1 := by
  rw [Matrix.adjugate_mul, det_groupMatrix, one_smul]

variable {ε}

/-- The values of the functions of the group and the slice at a point of the cap. -/
theorem capEval_groupMatrix (g : (specialLinear 3).Point) (p : ℂ × ℂ) :
    ((capEval g p).comp ε.toAlgHom).mapMatrix (groupMatrix ε) =
      AlgHom.mapMatrix (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ) (generic ℂ 3) := by
  ext i j
  refine (congrArg (capEval g p) (ε.apply_symm_apply _)).trans ?_
  exact capEval_C g p _

variable (hZ : IsCapCoordinates Z ε)
include hZ

/-- **The moment map is `g M g⁻¹`.** -/
theorem IsCapCoordinates.capMomentMatrix_eq :
    capMomentMatrix Z = groupMatrix ε * capSliceMatrix ε * (groupMatrix ε).adjugate := by
  refine Matrix.ext fun i j ↦ ε.injective (sub_eq_zero.1 (eq_zero_of_capEval fun g p ↦ ?_))
  rw [map_sub, sub_eq_zero]
  let ψ : Z.carrier →ₐ[ℂ] ℂ := (capEval g p).comp ε.toAlgHom
  let γ : Matrix (Fin 3) (Fin 3) ℂ :=
    AlgHom.mapMatrix (g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ) (generic ℂ 3)
  let M : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; p.1, 0, 1; p.2, p.1, 0]
  have hdet : γ.det = 1 := (AlgHom.map_det _ _).symm.trans
    ((congrArg g (SpecialLinearFunctions.det_generic ℂ 3)).trans (map_one g))
  have hγ : γ.adjugate * γ = 1 := by rw [Matrix.adjugate_mul, hdet, one_smul]
  have hM : ψ.mapMatrix (capSliceMatrix ε) = M := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ψ, M, capSliceMatrix]
  have hA : mat (PointDerivation.adjoint (pointInv g) (dualVector i j)) =
      γ.adjugate * mat (dualVector i j) * γ := by
    refine (SpecialLinearFunctions.tangentMatrix_adjoint_point (pointInv g) _).trans ?_
    rw [show AlgHom.mapMatrix (pointInv g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ) (generic ℂ 3) =
      γ.adjugate from (Matrix.ext fun a b ↦ congrArg g
        (SpecialLinearFunctions.antipodeAlg_entry ℂ 3 a b)).trans (AlgHom.map_adjugate _ _),
      Matrix.adjugate_adjugate _ (by simp), hdet, one_pow, one_smul]
    rfl
  change capEval g p (ε ((Z.action ()).comoment (dualVector i j))) =
    ψ.mapMatrix (groupMatrix ε * capSliceMatrix ε * (groupMatrix ε).adjugate) i j
  rw [hZ.capEval_comoment, map_mul, map_mul, AlgHom.map_adjugate, capEval_groupMatrix, hM]
  change (M * mat (PointDerivation.adjoint (pointInv g) (dualVector i j))).trace = _
  rw [hA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
    trace_mul_dualVector, Matrix.trace_mul_cycle, hγ, Matrix.one_mul]
  simp [M, Matrix.trace_fin_three, γ]

omit hZ in
/-- Conjugates by the entries of the group multiply as the conjugated matrices. -/
theorem conj_mul_conj (A B : Matrix (Fin 3) (Fin 3) Z.carrier) :
    groupMatrix ε * A * (groupMatrix ε).adjugate *
        (groupMatrix ε * B * (groupMatrix ε).adjugate) =
      groupMatrix ε * (A * B) * (groupMatrix ε).adjugate := by
  calc _ = groupMatrix ε * A * ((groupMatrix ε).adjugate * groupMatrix ε) * B *
        (groupMatrix ε).adjugate := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [adjugate_mul_groupMatrix, Matrix.mul_one, Matrix.mul_assoc]

/-- The first parameter is a quarter of the trace of the square. -/
theorem IsCapCoordinates.trace_sq :
    (capMomentMatrix Z * capMomentMatrix Z).trace = (4 : ℂ) • ε.symm (MvPolynomial.X 0) := by
  rw [hZ.capMomentMatrix_eq, conj_mul_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    adjugate_mul_groupMatrix,
    Matrix.one_mul, Algebra.smul_def, map_ofNat]
  simp [capSliceMatrix, Matrix.trace_fin_three]
  ring

/-- The second parameter is a third of the trace of the cube. -/
theorem IsCapCoordinates.trace_cube :
    (capMomentMatrix Z * capMomentMatrix Z * capMomentMatrix Z).trace =
      (3 : ℂ) • ε.symm (MvPolynomial.X 1) := by
  rw [hZ.capMomentMatrix_eq, conj_mul_conj, conj_mul_conj, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, adjugate_mul_groupMatrix, Matrix.one_mul, Algebra.smul_def, map_ofNat]
  simp [capSliceMatrix, Matrix.trace_fin_three]
  ring

/-- The moment map differentiates the entries of the group by left translation. -/
theorem IsCapCoordinates.bracket_comoment_groupMatrix (ξ : Lie) (i j : Fin 3) :
    Z.poisson.bracket ((Z.action ()).comoment ξ) (groupMatrix ε i j) =
      -∑ k, mat ξ i k • groupMatrix ε k j := by
  have := smooth_functions
  let a := Z.action ()
  let S : Fin 3 → Fin 3 → (specialLinear 3).functions := fun i k ↦ (generic ℂ 3).adjugate i k
  have hu : a.coaction.coact (groupMatrix ε i j) = ∑ k, groupMatrix ε k j ⊗ₜ[ℂ] S i k := by
    refine evalPoint_ext fun g ↦ ?_
    rw [a.evalPoint_coact, map_sum]
    simp only [evalPoint_tmul]
    suffices ∀ g : SpecialLinearFunctions ℂ 3 →ₐ[ℂ] ℂ, leftShift (pointInv g) (entry ℂ 3 i j) =
        ∑ k, g ((generic ℂ 3).adjugate i k) • entry ℂ 3 k j by
      refine ((ε.eq_symm_apply).2 (hZ.act_base g (entry ℂ 3 i j))).trans ?_
      exact (congrArg (baseMap ε) (this g)).trans ((map_sum _ _ _).trans
        (Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _))
    intro g
    change (Algebra.TensorProduct.lid ℂ (SpecialLinearFunctions ℂ 3))
      (Algebra.TensorProduct.map (pointInv g) (AlgHom.id ℂ _)
        (SpecialLinearFunctions.comulAlg ℂ 3 (entry ℂ 3 i j))) = _
    rw [SpecialLinearFunctions.comulAlg_entry, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul]
    exact congrArg (fun f ↦ g f • entry ℂ 3 k j)
      (SpecialLinearFunctions.antipodeAlg_entry ℂ 3 i k)
  rw [a.bracket_comoment, RightComodule.formAction_apply, hu, map_sum, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← neg_smul]
  exact congrArg (· • groupMatrix ε k j) (toForm_adjugate_generic ξ i k)

/-- The dual vectors move the entries of the group. -/
theorem IsCapCoordinates.bracket_dualVector (a b i j : Fin 3) :
    Z.poisson.bracket ((Z.action ()).comoment (dualVector a b)) (groupMatrix ε i j) =
      -((if b = i then groupMatrix ε a j else 0) -
        if a = b then (3⁻¹ : ℂ) • groupMatrix ε i j else 0) := by
  rw [hZ.bracket_comoment_groupMatrix]
  simp only [mat_dualVector, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [sub_smul, ite_and, ite_smul, Finset.sum_sub_distrib]

/-- The parameters commute with the moment map. -/
theorem IsCapCoordinates.bracket_comoment_param (ξ : Lie) (m : Fin 2) :
    Z.poisson.bracket ((Z.action ()).comoment ξ) (ε.symm (MvPolynomial.X m)) = 0 := by
  have := smooth_functions
  rw [(Z.action ()).bracket_comoment_eq_infinitesimal]
  exact infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm ξ)
    ((Z.action ()).mem_invariants fun g ↦ hZ.act_param g m)

end GarsideBaxter.MooreTachikawa.SlThree
