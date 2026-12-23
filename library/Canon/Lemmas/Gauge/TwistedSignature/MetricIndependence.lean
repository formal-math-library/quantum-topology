/-
The spectral flow of a flat connection does not depend on the metric.
-/
import Canon.Lemmas.Gauge.TwistedSignature.FlowTransfer
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Flow

/-!
# The spectral flow of a flat connection for two metrics

With values in imaginary quaternions the operators of the multiples of an `SU(2)` connection are
twisted operators of skew coefficients. For a flat connection, and for the trivial one, whose
first cohomology vanishes these coefficients are exact in degree one, so the flow and the kernel
at the end do not depend on the metric.

## Main results

* `Gauge.IsSpectralFlow.eq_of_hasConstantKernel`, `Gauge.IsSpectralFlow.eq_of_metric`: the classes
  of two metrics are equal.
-/

open MeasureTheory
open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Quaternion

/-- The quaternions with zero real part. -/
abbrev imaginaryPart : Submodule ℝ ℍ[ℝ] :=
  LinearMap.ker (realPartCLM : ℍ[ℝ] →ₗ[ℝ] ℝ)

/-- The projection to the quaternions with zero real part. -/
def imaginaryProjection : ℍ[ℝ] →L[ℝ] imaginaryPart :=
  (ContinuousLinearMap.id ℝ ℍ[ℝ] - realPartCLM.smulRight (1 : ℍ[ℝ])).codRestrict imaginaryPart
    fun q => by
      change ((q - q.re • (1 : ℍ[ℝ]) : ℍ[ℝ])).re = 0
      simp

/-- The projection fixes the quaternions with zero real part. -/
theorem imaginaryProjection_apply (q : ℍ[ℝ]) (hq : q.re = 0) :
    (imaginaryProjection q : ℍ[ℝ]) = q := by
  change q - q.re • (1 : ℍ[ℝ]) = q
  rw [hq, zero_smul, sub_zero]

/-- The matrix of an imaginary quaternion. -/
def imaginaryToMatrix : imaginaryPart →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  toMatrixCLM.comp imaginaryPart.subtypeL

/-- The imaginary quaternion of a matrix. -/
def ofMatrixImaginary : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] imaginaryPart :=
  imaginaryProjection.comp ofMatrixCLM

/-- An imaginary quaternion is read off from its matrix. -/
theorem ofMatrixImaginary_imaginaryToMatrix (w : imaginaryPart) :
    ofMatrixImaginary (imaginaryToMatrix w) = w :=
  Subtype.ext <| (congrArg (fun q => (imaginaryProjection q : ℍ[ℝ]))
    (ofMatrixCLM_toMatrix (w : ℍ[ℝ]))).trans (imaginaryProjection_apply _ w.2)

/-- The imaginary quaternions are the Lie algebra of `SU(2)`. -/
theorem range_imaginaryToMatrix :
    LinearMap.range (imaginaryToMatrix : imaginaryPart →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) =
      Submodule.span ℝ (Gauge.lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  refine le_antisymm ?_ fun X hX => ?_
  · rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span (toMatrix_mem_lieAlgebra w.2)
  · obtain ⟨q, hq, rfl⟩ := exists_toMatrix_eq_of_mem_span_lieAlgebra hX
    exact ⟨⟨q, hq⟩, rfl⟩

end Quaternion

namespace Gauge

open Quaternion (imaginaryPart imaginaryProjection imaginaryToMatrix ofMatrixImaginary)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g gA gB : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- The bracket with a connection on imaginary quaternions. -/
def adjointForm (A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (imaginaryPart →L[ℝ] imaginaryPart) :=
  compForm (fun _ : M => (ContinuousLinearMap.compL ℝ imaginaryPart ℍ[ℝ] imaginaryPart
      imaginaryProjection).comp
    ((ContinuousLinearMap.compL ℝ imaginaryPart ℍ[ℝ] ℍ[ℝ]).flip imaginaryPart.subtypeL)) 1
    (pairForm (quaternionForm A) (quaternionForm A))

/-- The values of the bracket are those in quaternions. -/
theorem coe_adjointForm_apply (x : M) (v : Fin 1 → TangentSpace (𝓡 3) x) (w : imaginaryPart) :
    (adjointForm A x v w : ℍ[ℝ]) = pairForm (quaternionForm A) (quaternionForm A) x v w :=
  Quaternion.imaginaryProjection_apply _ <| by
    change (quaternionForm A x v * w - w * quaternionForm A x v).re = 0
    simp only [Quaternion.re_sub, Quaternion.re_mul]
    ring

/-- The bracket on imaginary quaternions is skew. -/
theorem adjointForm_mem_skewCoefficients :
    adjointForm A ∈ skewCoefficients (𝓡 3) M imaginaryPart := by
  have h := pairForm_mem_skewCoefficients (I := 𝓡 3) (M := M)
    (quaternionForm_mem_imaginaryForms (A := A)) (quaternionForm_mem_imaginaryForms (A := A))
  refine ⟨Manifold.IsSmoothForm.clm_comp contMDiff_const h.1, fun x v p q => ?_⟩
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_adjointForm_apply, coe_adjointForm_apply]
  exact h.2 x v p q

/-- The bracket, read in matrices. -/
theorem imaginaryToMatrix_adjointForm (x : M) (v : TangentSpace (𝓡 3) x) (w : imaginaryPart) :
    imaginaryToMatrix (adjointForm A x ![v] w) =
      A x ![v] * imaginaryToMatrix w - imaginaryToMatrix w * A x ![v] := by
  change Quaternion.toMatrix (adjointForm A x ![v] w : ℍ[ℝ]) =
    A x ![v] * Quaternion.toMatrix (w : ℍ[ℝ]) - Quaternion.toMatrix (w : ℍ[ℝ]) * A x ![v]
  rw [coe_adjointForm_apply, pairForm_apply, map_sub, map_mul, map_mul, toMatrix_quaternionForm]

/-- The coefficient of a multiple of a connection. -/
theorem adjointForm_smul (t : ℝ) : adjointForm (t • A) = t • adjointForm A := by
  unfold adjointForm
  rw [← map_smul, ← segment_quaternionForm, zero_add, sub_zero]

/-- The eigenspaces of the operators of the multiples of a connection. -/
theorem eigenspace_oddSignatureOperator_smul (t μ : ℝ) :
    SpectralFlow.eigenspace (IsSpectralFlow.oddSignatureOperator (t • A) g o) μ =
      (SpectralFlow.eigenspace (twistedSignature (t • adjointForm A) g o) μ).map
        ((compForm (fun _ : M => imaginaryToMatrix) 1).prodMap
          (compForm (fun _ : M => imaginaryToMatrix) 3)) := by
  rw [← adjointForm_smul]
  exact eigenspace_oddSignatureOperator_eq_map (t • A) imaginaryToMatrix ofMatrixImaginary
    Quaternion.ofMatrixImaginary_imaginaryToMatrix Quaternion.range_imaginaryToMatrix
    imaginaryToMatrix_adjointForm μ

omit [IsManifold (𝓡 3) ∞ M] in
/-- A pair of forms of imaginary quaternions is determined by its matrices. -/
theorem prodMap_imaginaryToMatrix_injective :
    Function.Injective ((compForm (I := 𝓡 3) (fun _ : M => imaginaryToMatrix) 1).prodMap
      (compForm (I := 𝓡 3) (fun _ : M => imaginaryToMatrix) 3)) :=
  Function.LeftInverse.injective (g := (compForm (fun _ : M => ofMatrixImaginary) 1).prodMap
    (compForm (fun _ : M => ofMatrixImaginary) 3)) fun p => Prod.ext
    (compForm_compForm (fun _ => Quaternion.ofMatrixImaginary_imaginaryToMatrix) p.1)
    (compForm_compForm (fun _ => Quaternion.ofMatrixImaginary_imaginaryToMatrix) p.2)

variable (g o A) in
/-- The kernel of the operator of a connection has the dimension of that of its coefficient. -/
theorem eigenCount_oddSignatureOperator_zero_eq :
    SpectralFlow.eigenCount (IsSpectralFlow.oddSignatureOperator A g o) {0} =
      SpectralFlow.eigenCount (twistedSignature (adjointForm A) g o) {0} :=
  SpectralFlow.eigenCount_eq_of_forall_eigenspace _ prodMap_imaginaryToMatrix_injective fun μ _ =>
    eigenspace_oddSignatureOperator_eq_map A imaginaryToMatrix ofMatrixImaginary
      Quaternion.ofMatrixImaginary_imaginaryToMatrix Quaternion.range_imaginaryToMatrix
      imaginaryToMatrix_adjointForm μ

/-- A flat connection without first cohomology is exact in degree one. -/
theorem isExactAtOne_adjointForm (hA : A.IsFlat) (hH : Subsingleton (A.twistedCohomology 1)) :
    IsExactAtOne (adjointForm A) :=
  ⟨fun _ hf hdf => twistedExtDeriv_twice_of_isFlat hA
      Quaternion.ofMatrixImaginary_imaginaryToMatrix imaginaryToMatrix_adjointForm hf hdf,
    fun _ ha hda => exists_eq_twistedExtDeriv_of_subsingleton hH
      Quaternion.ofMatrixImaginary_imaginaryToMatrix Quaternion.range_imaginaryToMatrix
      imaginaryToMatrix_adjointForm ha hda⟩

/-- The zero multiple of a connection is flat. -/
theorem isFlat_zero_smul (A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :
    ((0 : ℝ) • A).IsFlat := fun x => by
  change (Manifold.extDeriv (𝓡 3) ((0 : ℝ) • A.toFun) +
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      ((0 : ℝ) • A.toFun) ((0 : ℝ) • A.toFun)) x = 0
  rw [Manifold.extDeriv_smul, Manifold.wedgeOne_smul_right, zero_smul, zero_smul, add_zero]
  rfl

variable [T2Space M] [CompactSpace M]

/-- **The spectral flow does not depend on the metric** if the kernels at the trivial connection
and at `A` have the same dimension for all metrics. -/
theorem IsSpectralFlow.eq_of_hasConstantKernel
    (h0 : HasConstantKernel o (adjointForm ((0 : ℝ) • A)))
    (h1 : HasConstantKernel o (adjointForm A)) {i j : ZMod 8}
    (hi : IsSpectralFlow gA o A i) (hj : IsSpectralFlow gB o A j) : i = j := by
  have hΦ := adjointForm_mem_skewCoefficients (A := A)
  have e0 : adjointForm ((0 : ℝ) • A) = 0 := by
    rw [adjointForm_smul]
    funext x
    exact zero_smul ℝ (adjointForm A x)
  rw [e0] at h0
  have flow : ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (n : ℤ),
      SpectralFlow.IsSpectralFlow
        (fun t : ℝ => twistedSignature (t • adjointForm A) g o) 0 1 n →
      SpectralFlow.IsSpectralFlow
        (fun t : ℝ => IsSpectralFlow.oddSignatureOperator (t • A) g o) 0 1 n := fun g n hn =>
    hn.of_eigenspace_eq_map_injective _ prodMap_imaginaryToMatrix_injective fun t μ =>
      eigenspace_oddSignatureOperator_smul t μ
  obtain ⟨n, hn, rfl⟩ := hi
  obtain ⟨m, hm, rfl⟩ := hj
  let _ := (pairCharts gA o imaginaryPart).normedAddCommGroup volume
  let _ := (pairCharts gA o imaginaryPart).innerProductSpace volume
  obtain ⟨k, hk⟩ := (pairRealisation gA o imaginaryPart).exists_segmentFlow (zero_mem _) hΦ
  simp only [IsSegmentFlow, zero_add, sub_zero] at hk
  have hk' := (isSpectralFlow_twistedSignature_iff gA gB o hΦ h0 h1).1 hk
  rw [hn.unique (flow gA k hk), hm.unique (flow gB k hk'), eigenCount_oddSignatureOperator_zero_eq,
    eigenCount_oddSignatureOperator_zero_eq, h1 gA gB]

/-- **The spectral flow does not depend on the metric.** For a flat connection `A` such that `A`
and the trivial connection have no first cohomology, two metrics give the same class. -/
theorem IsSpectralFlow.eq_of_metric (hA : A.IsFlat) (hH : Subsingleton (A.twistedCohomology 1))
    (h0 : Subsingleton (((0 : ℝ) • A).twistedCohomology 1)) {i j : ZMod 8}
    (hi : IsSpectralFlow gA o A i) (hj : IsSpectralFlow gB o A j) : i = j :=
  hi.eq_of_hasConstantKernel
    ((isExactAtOne_adjointForm (isFlat_zero_smul A) h0).hasConstantKernel
      adjointForm_mem_skewCoefficients)
    ((isExactAtOne_adjointForm hA hH).hasConstantKernel adjointForm_mem_skewCoefficients) hj

end Gauge

end
