/-
The flow of an SU(2) connection on matrices.
-/
import Canon.Lemmas.Gauge.SeifertFlow.MatrixFlow
import Canon.Lemmas.Gauge.TwistedSignature.SpecialUnitary
import Canon.Lemmas.Gauge.TwistedSignature.Split

/-!
# The flow of a connection, doubled

The matrices are two copies of the quaternions, so the flow from zero to `(A, A)` on matrices is
twice the spectral flow of the `SU(2)` connection `A`.

## Main results

* `Gauge.connectionMatrixForm`: the form of a connection as a skew-Hermitian form.
* `Gauge.flow_matrixPair_connection`: the doubling.
* `Gauge.eight_dvd_two_mul_sub_matrixDefect`: the flow of a connection through its defect.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open Quaternion (ofMatrixCLM)

/-- The matrices of quaternions are fixed by the conjugation. -/
theorem quaternionConj_toMatrix (q : ℍ[ℝ]) :
    quaternionConj (Quaternion.toMatrix q) = Quaternion.toMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionConj, Quaternion.toMatrix_apply]

/-- A fixed matrix of the conjugation is the matrix of a quaternion. -/
theorem toMatrix_ofMatrixCLM_of_quaternionConj_eq {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : quaternionConj X = X) : Quaternion.toMatrix (ofMatrixCLM X) = X := by
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [quaternionConj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 h11
  refine (Quaternion.toMatrix_apply _).trans ?_
  change !![((X 0 0).re : ℂ) + (X 0 0).im * Complex.I, ((X 0 1).re : ℂ) + (X 0 1).im * Complex.I;
    -((X 0 1).re : ℂ) + (X 0 1).im * Complex.I, ((X 0 0).re : ℂ) - (X 0 0).im * Complex.I] = X
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [← h10, ← h11]

/-- The quaternion of the real part of a value. -/
def valueRePart : MatrixValues →L[ℝ] ℍ[ℝ] :=
  ofMatrixCLM.comp (valueMatrix.toContinuousLinearMap.comp
    ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ MatrixValues + conjValues)))

/-- The quaternion of the imaginary part of a value. -/
def valueImPart : MatrixValues →L[ℝ] ℍ[ℝ] :=
  valueRePart.comp (matrixMulLeft ((-Complex.I) • 1))

/-- The real part of a value as a matrix. -/
theorem toMatrix_valueRePart (w : MatrixValues) :
    Quaternion.toMatrix (valueRePart w) =
      (1 / 2 : ℝ) • (valueMatrix w + quaternionConj (valueMatrix w)) := by
  have h : valueMatrix ((1 / 2 : ℝ) • (w + conjValues w)) =
      (1 / 2 : ℝ) • (valueMatrix w + quaternionConj (valueMatrix w)) := by simp
  change Quaternion.toMatrix (ofMatrixCLM (valueMatrix ((1 / 2 : ℝ) • (w + conjValues w)))) = _
  rw [h, toMatrix_ofMatrixCLM_of_quaternionConj_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionConj] <;> ring

/-- The matrices of quaternions among the values. -/
def realValue : ℍ[ℝ] →L[ℝ] MatrixValues :=
  valueMatrix.symm.toContinuousLinearMap.comp Quaternion.toMatrixCLM

/-- The matrix of a quaternion among the values. -/
theorem valueMatrix_realValue (q : ℍ[ℝ]) : valueMatrix (realValue q) = Quaternion.toMatrix q :=
  valueMatrix.apply_symm_apply _

/-- The imaginary multiples of the matrices of quaternions among the values. -/
def imValue : ℍ[ℝ] →L[ℝ] MatrixValues :=
  (matrixMulLeft (Complex.I • 1)).comp realValue

/-- The two parts and the two kinds of values are inverse to each other. -/
theorem valueParts_realValue (q : ℍ[ℝ]) :
    valueRePart (realValue q) = q ∧ valueImPart (realValue q) = 0 ∧
      valueRePart (imValue q) = 0 ∧ valueImPart (imValue q) = q := by
  have h : ∀ w, Quaternion.toMatrix (valueImPart w) = (1 / 2 : ℝ) •
      (valueMatrix (matrixMulLeft ((-Complex.I) • 1) w) +
        quaternionConj (valueMatrix (matrixMulLeft ((-Complex.I) • 1) w))) := fun w =>
    toMatrix_valueRePart _
  have hi : valueMatrix (imValue q) = Complex.I • Quaternion.toMatrix q := by
    rw [imValue, ContinuousLinearMap.comp_apply, valueMatrix_mulLeft, valueMatrix_realValue,
      smul_mul_assoc, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Quaternion.toMatrix_injective <;>
    simp only [h, toMatrix_valueRePart, valueMatrix_mulLeft, valueMatrix_realValue, hi, map_zero,
      smul_mul_assoc, one_mul, smul_smul] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionConj, Quaternion.toMatrix_apply] <;> ring

/-- Every value is the sum of its two parts. -/
theorem realValue_add_imValue (w : MatrixValues) :
    realValue (valueRePart w) + imValue (valueImPart w) = w := by
  refine valueMatrix.injective ?_
  rw [map_add, imValue, ContinuousLinearMap.comp_apply, valueMatrix_mulLeft, valueMatrix_realValue,
    valueMatrix_realValue, valueImPart, ContinuousLinearMap.comp_apply, toMatrix_valueRePart,
    toMatrix_valueRePart, valueMatrix_mulLeft]
  simp only [smul_mul_assoc, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionConj] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The form of an `SU(2)` connection as a skew-Hermitian form. -/
def connectionMatrixForm (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    skewHermitianForms I M :=
  ⟨A.toFun, A.smooth', fun x v => by
    rw [← toMatrix_quaternionForm (A := A) x v, ← Matrix.star_eq_conjTranspose,
      ← Quaternion.toMatrix_star, ← map_neg,
      Quaternion.star_eq_neg.mpr (quaternionForm_mem_imaginaryForms.2 x v)]⟩

/-- The form of a connection is quaternionic. -/
theorem isQuaternionicForm_connectionMatrixForm
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    IsQuaternionicForm (connectionMatrixForm A).1 := fun x v => by
  change quaternionConj (A x v) = A x v
  rw [← toMatrix_quaternionForm (A := A) x v, quaternionConj_toMatrix]

/-- The two parts turn the coefficient of a connection into that with quaternion values. -/
theorem turns_valueRePart_valueImPart
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    Turns (fun _ : M => valueRePart)
        (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)).1
        (pairForm (quaternionForm A) (quaternionForm A)) ∧
      Turns (fun _ : M => valueImPart)
        (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)).1
        (pairForm (quaternionForm A) (quaternionForm A)) := by
  have key : ∀ x (v : Fin 1 → TangentSpace I x) (w : MatrixValues),
      pairForm (quaternionForm A) (quaternionForm A) x v (valueRePart w) =
        valueRePart (matrixPairForm A.toFun A.toFun x v w) := fun x v w =>
    Quaternion.toMatrix_injective <| by
      rw [pairForm_apply, map_sub, map_mul, map_mul, toMatrix_quaternionForm, toMatrix_valueRePart,
        toMatrix_valueRePart, valueMatrix_matrixPairForm]
      have hA : quaternionConj (A x v) = A x v := isQuaternionicForm_connectionMatrixForm A x v
      have hs : quaternionConj (A x v * valueMatrix w - valueMatrix w * A x v) =
          A x v * quaternionConj (valueMatrix w) - quaternionConj (valueMatrix w) * A x v := by
        conv_rhs => rw [← hA]
        simp only [← quaternionConj_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [quaternionConj] <;> ring
      change _ = (1 / 2 : ℝ) • (_ + quaternionConj (A x v * valueMatrix w - valueMatrix w * A x v))
      rw [hs, mul_smul_comm, smul_mul_assoc, ← smul_sub]
      congr 1
      change _ = A x v * valueMatrix w - valueMatrix w * A x v + _
      noncomm_ring
  refine ⟨fun x v w => ?_, fun x v w => ?_⟩
  · rw [mfderiv_const]
    exact (add_zero _).trans (key x ![v] w)
  · rw [mfderiv_const]
    refine (add_zero _).trans ((key x ![v] _).trans (congrArg valueRePart ?_))
    exact matrixPairForm_mulLeft (connectionMatrixForm A) (connectionMatrixForm A)
      (fun x v => by simp) x ![v] w

variable [FiniteDimensional ℝ E]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} {S S' S'' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [NormedAddCommGroup S'']
  [InnerProductSpace ℝ S'']

/-- **Doubling.** On matrices the flow from zero to `(A, A)` is twice that of the connection. -/
theorem flow_matrixPair_connection (R : RegularRealisation MatrixValues g o S)
    (R' : RegularRealisation ℍ[ℝ] g o S') (R₁ : RegularRealisation ℝ g o S'')
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 n) :
    R.family.flow (matrixPair I M (0, 0))
      (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)) = 2 * n := by
  have hn := isSegmentFlow_quaternionForm R' R₁ h
  have hm := R.flow_eq_iff.mp (rfl : R.family.flow (matrixPair I M (0, 0))
    (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)) = _)
  have h0 : ∀ L : MatrixValues →L[ℝ] ℍ[ℝ],
      Turns (fun _ : M => L) (matrixPair I M (0, 0)).1 0 := fun L x v w => by
    rw [mfderiv_const, coe_matrixPair]
    have hz : matrixPairForm (0 : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ]
        Matrix (Fin 2) (Fin 2) ℂ) 0 x ![v] w = 0 := valueMatrix.injective <| by
      simp [valueMatrix_matrixPairForm]
    change (0 : ℍ[ℝ]) + _ = L (matrixPairForm 0 0 x ![v] w)
    rw [hz, map_zero]
    exact add_zero _
  have e := hm.eq_add_of_turns valueRePart valueImPart realValue imValue
    (fun y => (valueParts_realValue y).1) (fun y => (valueParts_realValue y).2.2.1)
    (fun y => (valueParts_realValue y).2.1) (fun y => (valueParts_realValue y).2.2.2)
    realValue_add_imValue (h0 _) (turns_valueRePart_valueImPart A).1 (h0 _)
    (turns_valueRePart_valueImPart A).2 hn hn
  rw [e]
  ring

/-- **The flow of a connection through its defect.** Twice the flow is the defect modulo eight. -/
theorem eight_dvd_two_mul_sub_matrixDefect (R : RegularRealisation MatrixValues g o S)
    (R' : RegularRealisation ℍ[ℝ] g o S') (R₁ : RegularRealisation ℝ g o S'')
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow
      (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 n) :
    (8 : ℤ) ∣ 2 * n - matrixDefect R (connectionMatrixForm A) (connectionMatrixForm A) := by
  rw [← flow_matrixPair_connection R R' R₁ A h]
  exact eight_dvd_flow_sub_matrixDefect R (isQuaternionicForm_connectionMatrixForm A)

end Gauge

end
