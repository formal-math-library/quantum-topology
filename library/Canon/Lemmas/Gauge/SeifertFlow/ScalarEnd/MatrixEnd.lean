/-
The pair of an irreducible rigid flat connection with itself, as a flat end.
-/
import Canon.Lemmas.Gauge.SeifertFlow.MatrixExact
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd.Flow

/-!
# The flat end of a connection

On a connected manifold let `A` be an irreducible flat `SU(2)` connection, and let neither `A` nor
the trivial connection have first cohomology. Twisted by `X ↦ [A, X]`, the parallel functions with
matrix values are the constant scalars and closed one-forms are exact, so multiplication by an
imaginary number is the direction of a flat end with the scalars as parallel values.

## Main definitions and results

* `Gauge.scalarValues`: the scalars among the values, with `Gauge.finrank_scalarValues`.
* `Gauge.isFlatEnd_matrixPair`: the flat end.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- The scalar matrices among the values. -/
def scalarValue : ℂ →L[ℝ] MatrixValues :=
  valueMatrix.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.toSpanSingleton ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)).restrictScalars ℝ)

/-- The matrix of a scalar value. -/
@[simp]
theorem valueMatrix_scalarValue (z : ℂ) : valueMatrix (scalarValue z) = z • 1 :=
  valueMatrix.apply_symm_apply _

/-- The scalars among the values. -/
def scalarValues : Submodule ℝ MatrixValues :=
  LinearMap.range (scalarValue : ℂ →ₗ[ℝ] MatrixValues)

/-- The scalars form a real plane. -/
theorem finrank_scalarValues : Module.finrank ℝ scalarValues = 2 := by
  have h : Function.Injective (scalarValue : ℂ →ₗ[ℝ] MatrixValues) := fun z w e => by
    have := congrArg (fun q => valueMatrix q 0 0) e
    simpa using this
  rw [scalarValues, ← (LinearEquiv.ofInjective _ h).finrank_eq, Complex.finrank_real_complex]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- The values of the pair of a connection with itself. -/
theorem valueMatrix_matrixPair_self (x : M) (v : Fin 1 → TangentSpace I x) (w : MatrixValues) :
    valueMatrix ((matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)).1 x v w) =
      A x v * valueMatrix w - valueMatrix w * A x v := by
  rw [coe_matrixPair, valueMatrix_matrixPairForm]
  rfl

/-- The pair of a flat connection with itself is flat. -/
theorem twistedCurvature_matrixPair_self (hA : A.IsFlat) (x : M) (u v : TangentSpace I x) :
    twistedCurvature (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)).1 x u v =
      0 := by
  have hs : Manifold.IsSmoothForm I A.toFun := A.smooth'
  have hd : Manifold.extDeriv I
      (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)).1 x ![u, v] =
      (matrixMulLeft - matrixMulRight) (Manifold.extDeriv I A.toFun x ![u, v]) := by
    have e : (matrixPair I M (connectionMatrixForm A, connectionMatrixForm A)).1 =
        fun y => (matrixMulLeft - matrixMulRight).compContinuousAlternatingMap (A.toFun y) :=
      oneForm_ext fun y w => ContinuousLinearMap.ext fun X => by
        simp [coe_matrixPair, matrixPairForm, compForm_apply, connectionMatrixForm]
    rw [e, Manifold.extDeriv_comp_continuousLinearMap _ hs]
    rfl
  have hc : Manifold.extDeriv I A.toFun x ![u, v] =
      A x ![v] * A x ![u] - A x ![u] * A x ![v] := by
    have h := congrArg (fun F => F ![u, v]) (hA x)
    simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      Manifold.wedgeOne_apply_one, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.mul_apply'] at h
    rw [eq_neg_of_add_eq_zero_left h]
    exact neg_sub _ _
  refine ContinuousLinearMap.ext fun X => valueMatrix.injective ?_
  rw [twistedCurvature, hd]
  simp only [_root_.add_apply, _root_.sub_apply, map_add, map_sub, ContinuousLinearMap.comp_apply,
    valueMatrix_matrixPair_self, valueMatrix_mulLeft, valueMatrix_mulRight, hc,
    _root_.zero_apply, map_zero]
  noncomm_ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- **The flat end.** The pair of an irreducible flat connection with itself, if neither it nor
the trivial connection has first cohomology, with an imaginary factor as the direction. -/
theorem isFlatEnd_matrixPair [PreconnectedSpace M] (hA : A.IsFlat)
    (hi : A.IsIrreducible) (h1 : Subsingleton (A.twistedCohomology 1))
    (h0 : Subsingleton (((0 : ℝ) • A).twistedCohomology 1))
    {c : ℝ} (hc : c ≠ 0) :
    FibreData.IsFlatEnd (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).1
      (matrixMulLeft (((c : ℂ) * Complex.I) • 1)) scalarValues where
  mem := (matrixPair (𝓡 3) M (connectionMatrixForm A, connectionMatrixForm A)).2
  flat := twistedCurvature_matrixPair_self hA
  skew p q := by
    have key : ∀ w k l, matrixMulLeft (((c : ℂ) * Complex.I) • 1) w (k, l) =
        (c : ℂ) * Complex.I * w (k, l) := fun w k l => by
      rw [← valueMatrix_apply, valueMatrix_mulLeft, smul_mul_assoc, one_mul]
      rfl
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, key, Complex.inner]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  comm x v w := valueMatrix.injective <| by
    simp only [valueMatrix_matrixPair_self, valueMatrix_mulLeft, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_sub]
  map_mem := by
    rintro _ ⟨z, rfl⟩
    exact ⟨(c : ℂ) * Complex.I * z, valueMatrix.injective (by simp [smul_smul, mul_comm z])⟩
  injective := by
    rintro _ ⟨z, rfl⟩ h
    have h' := congrArg (fun q => valueMatrix q 0 0) h
    simp [hc, Complex.I_ne_zero] at h'
    simp [h']
  parallel := by
    rintro _ ⟨z, rfl⟩ x v
    exact valueMatrix.injective (by simp [valueMatrix_matrixPair_self])
  parallel_mem f hf hdf := by
    obtain ⟨w, ⟨z, hz⟩, hf'⟩ := SeifertFlow.exists_scalar_of_twistedExtDeriv_matrixPair hi hf hdf
    exact ⟨w, ⟨z, valueMatrix.injective ((valueMatrix_scalarValue z).trans hz.symm)⟩, hf'⟩
  exact _ ha hda := SeifertFlow.exists_eq_twistedExtDeriv_matrixPair hA h1 h0 ha hda

end Gauge

end
