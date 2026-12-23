/-
Coefficients acting on two-by-two complex matrices from both sides.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Transport
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pairs of forms acting on matrices

A pair `(a, b)` of one-forms with skew-Hermitian values twists the matrices by `X ↦ a X - X b`.
Unlike with quaternions, either side may contain scalars. Gauge transformations of either side,
the adjoint and the conjugation that fixes the quaternions intertwine these coefficients.

## Main definitions

* `Gauge.MatrixValues`: the matrices as a real inner product space.
* `Gauge.matrixPair`: the coefficient of a pair.
* `Gauge.quaternionConj`: the conjugation.

## Main results

* `Gauge.turns_matrixMul_right`: gauge transformations of the right factor.
* `Gauge.turns_adjointValues`, `Gauge.turns_conjValues`: the two symmetries.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix.Norms.L2Operator ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- Two-by-two complex matrices with the inner product `re tr (Xᴴ Y)`. -/
abbrev MatrixValues :=
  EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The matrix of a value. -/
def valueMatrix : MatrixValues ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (((WithLp.linearEquiv 2 ℝ (Fin 2 × Fin 2 → ℂ)).trans
    (LinearEquiv.curry ℝ ℂ (Fin 2) (Fin 2))).trans
    (Matrix.ofLinearEquiv ℝ)).toContinuousLinearEquiv

/-- The entries of the matrix of a value. -/
theorem valueMatrix_apply (w : MatrixValues) (i j : Fin 2) : valueMatrix w i j = w (i, j) :=
  rfl

/-- Multiplication of values from the left by a matrix. -/
def matrixMulLeft : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (MatrixValues →L[ℝ] MatrixValues) :=
  (ContinuousLinearMap.compL ℝ MatrixValues (Matrix (Fin 2) (Fin 2) ℂ) MatrixValues
      valueMatrix.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).bilinearComp
      (ContinuousLinearMap.id ℝ _) valueMatrix.toContinuousLinearMap)

/-- Multiplication of values from the right by a matrix. -/
def matrixMulRight : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] (MatrixValues →L[ℝ] MatrixValues) :=
  (ContinuousLinearMap.compL ℝ MatrixValues (Matrix (Fin 2) (Fin 2) ℂ) MatrixValues
      valueMatrix.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip.bilinearComp
      (ContinuousLinearMap.id ℝ _) valueMatrix.toContinuousLinearMap)

/-- The matrix of a product from the left. -/
@[simp]
theorem valueMatrix_mulLeft (A : Matrix (Fin 2) (Fin 2) ℂ) (w : MatrixValues) :
    valueMatrix (matrixMulLeft A w) = A * valueMatrix w :=
  valueMatrix.apply_symm_apply _

/-- The matrix of a product from the right. -/
@[simp]
theorem valueMatrix_mulRight (A : Matrix (Fin 2) (Fin 2) ℂ) (w : MatrixValues) :
    valueMatrix (matrixMulRight A w) = valueMatrix w * A :=
  valueMatrix.apply_symm_apply _

/-- The conjugation of matrices that fixes those of the quaternions. -/
def quaternionConj (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj (X 1 1), -conj (X 1 0); -conj (X 0 1), conj (X 0 0)]

/-- The conjugation is multiplicative. -/
theorem quaternionConj_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    quaternionConj (X * Y) = quaternionConj X * quaternionConj Y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionConj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The conjugation as a linear map of values. -/
def conjValues : MatrixValues →L[ℝ] MatrixValues :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => valueMatrix.symm (quaternionConj (valueMatrix w))
      map_add' := fun p q => valueMatrix.injective <| by
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [quaternionConj] <;> ring
      map_smul' := fun c p => valueMatrix.injective <| by
        simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [quaternionConj] }

/-- The matrix of a conjugate. -/
@[simp]
theorem valueMatrix_conjValues (w : MatrixValues) :
    valueMatrix (conjValues w) = quaternionConj (valueMatrix w) :=
  valueMatrix.apply_symm_apply _

/-- The conjugation is an involution. -/
theorem conjValues_conjValues (w : MatrixValues) : conjValues (conjValues w) = w :=
  valueMatrix.injective <| by
    simp only [valueMatrix_conjValues]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionConj]

/-- The adjoint as a linear map of values. -/
def adjointValues : MatrixValues →L[ℝ] MatrixValues :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => valueMatrix.symm (valueMatrix w).conjTranspose
      map_add' := fun p q => valueMatrix.injective <| by simp
      map_smul' := fun c p => valueMatrix.injective <| by simp }

/-- The matrix of an adjoint. -/
@[simp]
theorem valueMatrix_adjointValues (w : MatrixValues) :
    valueMatrix (adjointValues w) = (valueMatrix w).conjTranspose :=
  valueMatrix.apply_symm_apply _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I M) in
/-- The smooth one-forms with skew-Hermitian values. -/
def skewHermitianForms :
    Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {a | Manifold.IsSmoothForm I a ∧ ∀ (x : M) v, (a x v).conjTranspose = -a x v}
  add_mem' := fun h₁ h₂ => ⟨h₁.1.add h₂.1, fun x v => by simp [h₁.2 x v, h₂.2 x v, add_comm]⟩
  zero_mem' := ⟨Manifold.isSmoothForm_zero, fun _ _ => by simp⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun x v => by simp [h.2 x v]⟩

/-- The coefficient `X ↦ a X - X b` of a pair of one-forms with matrix values. -/
def matrixPairForm (a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues) :=
  compForm (fun _ : M => matrixMulLeft) 1 a - compForm (fun _ : M => matrixMulRight) 1 b

omit [IsManifold I ∞ M] in
/-- The matrices of the values of the coefficient of a pair. -/
theorem valueMatrix_matrixPairForm
    (a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (x : M)
    (v : Fin 1 → TangentSpace I x) (w : MatrixValues) :
    valueMatrix (matrixPairForm a b x v w) = a x v * valueMatrix w - valueMatrix w * b x v := by
  rw [← valueMatrix_mulLeft, ← valueMatrix_mulRight, ← map_sub]
  rfl

/-- The coefficient of a pair of skew-Hermitian forms is skew. -/
theorem matrixPairForm_mem_skewCoefficients
    {a b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (ha : a ∈ skewHermitianForms I M) (hb : b ∈ skewHermitianForms I M) :
    matrixPairForm a b ∈ skewCoefficients I M MatrixValues := by
  refine ⟨(Manifold.IsSmoothForm.clm_comp contMDiff_const ha.1).sub
    (Manifold.IsSmoothForm.clm_comp contMDiff_const hb.1), fun x v p q => ?_⟩
  have key : ∀ w k l, matrixPairForm a b x v w (k, l) =
      (a x v k 0 * w (0, l) + a x v k 1 * w (1, l)) -
        (w (k, 0) * b x v 0 l + w (k, 1) * b x v 1 l) := fun w k l => by
    rw [← valueMatrix_apply, valueMatrix_matrixPairForm]
    simp [Matrix.mul_apply, Fin.sum_univ_two, valueMatrix_apply]
  have e : ∀ (c : Matrix (Fin 2) (Fin 2) ℂ), c.conjTranspose = -c → ∀ k l,
      (c l k).re = -(c k l).re ∧ (c l k).im = (c k l).im := fun c hc k l => by
    have h := congrFun (congrFun hc k) l
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Matrix.neg_apply] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at h1 h2
    exact ⟨h1, by linarith⟩
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, key, Complex.inner,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_im]
  have a00 := e _ (ha.2 x v) 0 0
  have a11 := e _ (ha.2 x v) 1 1
  have a01 := e _ (ha.2 x v) 0 1
  have b00 := e _ (hb.2 x v) 0 0
  have b11 := e _ (hb.2 x v) 1 1
  have b01 := e _ (hb.2 x v) 0 1
  rw [show (a x v 0 0).re = 0 by linarith [a00.1], show (a x v 1 1).re = 0 by linarith [a11.1],
    a01.1, a01.2, show (b x v 0 0).re = 0 by linarith [b00.1],
    show (b x v 1 1).re = 0 by linarith [b11.1], b01.1, b01.2]
  ring

variable (I M) in
/-- The coefficient of a pair, as a linear map. -/
def matrixPair : skewHermitianForms I M × skewHermitianForms I M →ₗ[ℝ]
    skewCoefficients I M MatrixValues where
  toFun p := ⟨matrixPairForm p.1.1 p.2.1, matrixPairForm_mem_skewCoefficients p.1.2 p.2.2⟩
  map_add' p q := Subtype.ext <| by
    simp only [matrixPairForm, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    abel
  map_smul' c p := Subtype.ext <| by
    simp only [matrixPairForm, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul,
      RingHom.id_apply, smul_sub]

/-- The form underlying the coefficient of a pair. -/
theorem coe_matrixPair (p : skewHermitianForms I M × skewHermitianForms I M) :
    (matrixPair I M p).1 = matrixPairForm p.1.1 p.2.1 :=
  rfl

/-- The form `a'` is the gauge transform `u a w + u dw` of `a`. -/
def IsMatrixGauge (u w : M → Matrix (Fin 2) (Fin 2) ℂ)
    (a a' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), a' x ![v] = u x * a x ![v] * w x +
    u x * NormedSpace.fromTangentSpace (w x)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) w x v)

variable {u w : M → Matrix (Fin 2) (Fin 2) ℂ}
  {a a' b b' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}

omit [IsManifold I ∞ M] in
/-- Multiplication from the right by `w` turns `(a, b)` into `(a, b')`. -/
theorem turns_matrixMul_right (hw : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ w)
    (hwu : ∀ x, w x * u x = 1) (hb : IsMatrixGauge u w b b') :
    Turns (fun x => matrixMulRight (w x)) (matrixPairForm a b) (matrixPairForm a b') :=
  fun x v q => valueMatrix.injective <| by
    have hwx : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) w x :=
      (hw x).mdifferentiableAt (by simp)
    have hL : HasMFDerivAt I 𝓘(ℝ, MatrixValues →L[ℝ] MatrixValues)
        (fun y => matrixMulRight (w y)) x
        (matrixMulRight.comp (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) w x)) :=
      (matrixMulRight.hasMFDerivAt (x := w x)).comp x hwx.hasMFDerivAt
    rw [hL.mfderiv]
    change valueMatrix (matrixPairForm a b' x ![v] (matrixMulRight (w x) q) +
        matrixMulRight (NormedSpace.fromTangentSpace (w x)
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) w x v)) q) =
      valueMatrix (matrixMulRight (w x) (matrixPairForm a b x ![v] q))
    simp only [map_add, valueMatrix_matrixPairForm, valueMatrix_mulRight]
    rw [hb x v]
    have h1 : ∀ y : Matrix (Fin 2) (Fin 2) ℂ, w x * (u x * y) = y := fun y => by
      rw [← mul_assoc, hwu, one_mul]
    simp only [mul_add, mul_assoc, h1]
    noncomm_ring

omit [IsManifold I ∞ M] in
/-- The adjoint turns `(a, b)` into `(b, a)` for skew-Hermitian values. -/
theorem turns_adjointValues (ha : ∀ x v, (a x v).conjTranspose = -a x v)
    (hb : ∀ x v, (b x v).conjTranspose = -b x v) :
    Turns (fun _ : M => adjointValues) (matrixPairForm a b) (matrixPairForm b a) :=
  fun x v q => valueMatrix.injective <| by
    rw [mfderiv_const]
    refine (congrArg valueMatrix (add_zero _)).trans ?_
    simp [valueMatrix_matrixPairForm, ha, hb, sub_eq_add_neg, add_comm]

omit [IsManifold I ∞ M] in
/-- The conjugation turns `(a, b)` into the pair of the conjugates. -/
theorem turns_conjValues (ha : ∀ x v, a' x v = quaternionConj (a x v))
    (hb : ∀ x v, b' x v = quaternionConj (b x v)) :
    Turns (fun _ : M => conjValues) (matrixPairForm a b) (matrixPairForm a' b') :=
  fun x v q => valueMatrix.injective <| by
    rw [mfderiv_const]
    refine (congrArg valueMatrix (add_zero _)).trans ?_
    simp only [valueMatrix_matrixPairForm, valueMatrix_conjValues, ha, hb, ← quaternionConj_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionConj] <;> ring

end Gauge

end
