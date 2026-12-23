/-
The degree of a gauge transformation of a closed 3-manifold is an integer.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.Gauge.ChernSimons.MaurerCartanInteger
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.FrameVolume

/-!
# The degree is an integer

Through the matrices of the quaternions a gauge transformation `g` is a map to `SL(2, ℂ)`, and
`trace (g⁻¹ dg)³` on the frame is `-12` times the triple product of `g⁻¹ dg`.  As the periods of
that form lie in `24 π² ℤ`, the degree is an integer.

* `InstantonFloer.Closed.exists_int_gaugeDegree_eq`: the degree is an integer.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix.Norms.L2Operator
open Set MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed

/-- The adjugate of the matrix of a quaternion is that of its conjugate. -/
theorem adjugate_toMatrix (q : ℍ[ℝ]) :
    (Quaternion.toMatrix q).adjugate = Quaternion.toMatrix (star q) := by
  rw [Quaternion.toMatrix_apply, Quaternion.toMatrix_apply, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]

/-- The cubic trace expression of imaginary quaternions is a multiple of the triple product. -/
theorem trace_mul_lie_toMatrix (u v w : ℍ[ℝ]) (hu : u.re = 0) (hv : v.re = 0) (hw : w.re = 0) :
    (3 : ℝ) • (Quaternion.toMatrix u * (Quaternion.toMatrix v * Quaternion.toMatrix w -
        Quaternion.toMatrix w * Quaternion.toMatrix v)).trace = ((-12 * ⟪u, v * w⟫ : ℝ) : ℂ) := by
  rw [← map_mul, ← map_mul, ← map_sub, ← map_mul, Quaternion.trace_toMatrix, Complex.real_smul,
    ← Complex.ofReal_mul]
  congr 1
  simp [Quaternion.inner_def, hu, hv, hw]
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The degree is an integer.** -/
theorem exists_int_gaugeDegree_eq {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) :
    ∃ k : ℤ, gaugeDegree e g = k := by
  let G : Gauge.GaugeTransformation (𝓡 3) M (Gauge.specialLinearMker 2) :=
    Gauge.GaugeTransformation.ofDet (fun x => Quaternion.toMatrixCLM (g x))
      (Quaternion.toMatrixCLM.contMDiff.comp hg.1) fun x => by
        show (Quaternion.toMatrix (g x)).det = 1
        rw [Quaternion.det_toMatrix, Quaternion.normSq_eq_norm_mul_self, hg.2 x]
        simp
  obtain ⟨k, hk⟩ := Gauge.exists_int_integral_cubicFormOf_maurerCartan o G
  refine ⟨-k, ?_⟩
  have hθ : ∀ a x, G.maurerCartan x ![e.toFun a x] =
      Quaternion.toMatrix ((g x)⁻¹ * e.deriv a g x) := fun a x => by
    rw [G.maurerCartan_apply, G.differentialForm_apply, inv_eq_star_of_mem_gaugeGroup hg, map_mul,
      ← adjugate_toMatrix]
    congr 1
    exact Manifold.frameDeriv_clm_apply e.toFun a Quaternion.toMatrixCLM
      (mdifferentiableAt_of_mem_gaugeGroup hg x)
  rw [Manifold.integral_eq_integral_frameVolume_three (𝓡 3) o e.isFrame e.positive
    (Manifold.IsSmoothForm.continuousInCharts (𝓡 3) G.maurerCartan.isSmoothForm_cubicFormOf)] at hk
  have hre : ∀ a x, ((g x)⁻¹ * e.deriv a g x).re = 0 := fun a x => by
    rw [inv_eq_star_of_mem_gaugeGroup hg]
    exact re_star_mul_deriv e hg a x
  simp only [Gauge.Connection.cubicFormOf_apply Gauge.traceCLM_mul_comm, Gauge.traceCLM_apply, hθ,
    trace_mul_lie_toMatrix _ _ _ (hre 0 _) (hre 1 _) (hre 2 _)] at hk
  rw [integral_complex_ofReal, integral_const_mul,
    show (k : ℂ) * (24 * (Real.pi : ℂ) ^ 2) = ((k * (24 * Real.pi ^ 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_inj] at hk
  simp only [gaugeDegree]
  have hπ : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp
  push_cast
  linear_combination (-1 / 12 : ℝ) * hk

end InstantonFloer.Closed
