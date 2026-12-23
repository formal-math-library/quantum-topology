/-
The cubic periods of maps to SL(2, ℂ).
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Gauge.CheegerChernSimons.Reduction
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino

/-!
# Periods for `SL(2, ℂ)`

A map to `SL(2, ℂ)` is the matrix of the unit quaternion of its first column times a triangular
map, so on cycles the integral of its cubic form is `-12` times a period of the volume form of the
three-sphere.

## Main results

* `Gauge.exists_cubicPeriod_eq_of_two`: the periods lie in `24π² ℤ`.
-/

open RadialCone
open scoped Manifold ContDiff Matrix.Norms.L2Operator Quaternion Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Equal maps have equal periods. -/
theorem cubicPeriod_congr_fun {g g' : GaugeTransformation I M (specialLinearMker n)}
    (h : ∀ x, g x = g' x) (c : Manifold.SmoothSimplex I M 3 →₀ ℤ) :
    cubicPeriod g c = cubicPeriod g' c := by
  cases g; cases g'
  obtain rfl := funext h
  rfl

/-- The first column of a matrix as a quaternion. -/
def columnQuaternionCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (⟨(Y 0 0).re, (Y 0 0).im, -(Y 1 0).re, (Y 1 0).im⟩ : ℍ[ℝ])
      map_add' := fun X Y => QuaternionAlgebra.ext (by exact Complex.add_re (X 0 0) (Y 0 0))
        (Complex.add_im (X 0 0) (Y 0 0)) (neg_add (X 1 0).re (Y 1 0).re)
        (Complex.add_im (X 1 0) (Y 1 0))
      map_smul' := fun c Y => QuaternionAlgebra.ext (Complex.smul_re c (Y 0 0))
        (Complex.smul_im c (Y 0 0))
        ((congrArg Neg.neg (Complex.smul_re c (Y 1 0))).trans (smul_neg c (Y 1 0).re).symm)
        (Complex.smul_im c (Y 1 0)) }

theorem columnQuaternionCLM_apply (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    columnQuaternionCLM Y = (⟨(Y 0 0).re, (Y 0 0).im, -(Y 1 0).re, (Y 1 0).im⟩ : ℍ[ℝ]) := rfl

/-- The unit quaternion of the first column. -/
def unitColumn (Y : Matrix (Fin 2) (Fin 2) ℂ) : ℍ[ℝ] :=
  ‖columnQuaternionCLM Y‖⁻¹ • columnQuaternionCLM Y

theorem columnQuaternionCLM_ne_zero {Y : Matrix (Fin 2) (Fin 2) ℂ} (h : Y.det ≠ 0) :
    columnQuaternionCLM Y ≠ 0 := fun hz => by
  refine h (det_eq_zero_of_column_eq_zero 0 fun i => ?_)
  rw [columnQuaternionCLM_apply] at hz
  have h0 := congrArg QuaternionAlgebra.re hz
  have h1 := congrArg QuaternionAlgebra.imI hz
  have h2 := congrArg QuaternionAlgebra.imJ hz
  have h3 := congrArg QuaternionAlgebra.imK hz
  simp at h0 h1 h2 h3
  fin_cases i <;> apply Complex.ext <;> simp [h0, h1, h2, h3]

theorem norm_unitColumn {Y : Matrix (Fin 2) (Fin 2) ℂ} (h : Y.det ≠ 0) : ‖unitColumn Y‖ = 1 := by
  rw [unitColumn, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (columnQuaternionCLM_ne_zero h))]

theorem contDiffAt_unitColumn {Y : Matrix (Fin 2) (Fin 2) ℂ} (h : Y.det ≠ 0) :
    ContDiffAt ℝ ∞ unitColumn Y :=
  (((contDiffAt_norm ℝ (columnQuaternionCLM_ne_zero h)).comp Y
      columnQuaternionCLM.contDiff.contDiffAt).inv
    (norm_ne_zero_iff.2 (columnQuaternionCLM_ne_zero h))).smul
      columnQuaternionCLM.contDiff.contDiffAt

/-- The matrix of a unit quaternion has the matrix of the conjugate as adjugate. -/
theorem adjugate_toMatrix (q : ℍ[ℝ]) :
    (Quaternion.toMatrix q).adjugate = Quaternion.toMatrix (star q) := by
  rw [Quaternion.toMatrix_apply, Quaternion.toMatrix_apply, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp

/-- The cubic form of a map to the unit quaternions is `-12` times the volume form. -/
theorem realCubicForm_toMatrix (L : ℂ →L[ℝ] ℝ) {q : M → ℍ[ℝ]} (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hq1 : ∀ x, ‖q x‖ = 1) (K : GaugeTransformation I M (specialLinearMker 2))
    (hK : ∀ x, K x = Quaternion.toMatrix (q x)) :
    realCubicForm L K = (-12 * L 1) • Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ)
      (fun x => Quaternion.coordinates (q x)) (Manifold.coordForm sphereForm) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  let d : TangentSpace I x → ℍ[ℝ] := fun w => mvfderiv I q x w
  have hθ : ∀ w, K.maurerCartan x ![w] = Quaternion.toMatrix (star (q x) * d w) := fun w => by
    rw [GaugeTransformation.maurerCartan_apply, GaugeTransformation.differentialForm_apply,
      hK, adjugate_toMatrix, map_mul]
    refine congrArg (Quaternion.toMatrix (star (q x)) * ·) ?_
    rw [show K.toFun = fun y => Quaternion.toMatrixCLM (q y) from funext hK]
    exact congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => T w)
      (Manifold.mvfderiv_clm_comp Quaternion.toMatrixCLM ((hq x).mdifferentiableAt (by simp)))
  have hB : ∀ w : TangentSpace I x,
      mvfderiv I (fun y => Quaternion.coordinates (q y)) x w = Quaternion.coordinates (d w) :=
    fun w => congrArg (fun T : TangentSpace I x →L[ℝ] (Fin 4 → ℝ) => T w)
      (Manifold.mvfderiv_clm_comp Quaternion.coordinates ((hq x).mdifferentiableAt (by simp)))
  have key := Quaternion.re_star_mul_mul_commutator (q x) fun j => d (v j)
  rw [Quaternion.normSq_eq_norm_mul_self, hq1, mul_one, mul_one] at key
  beta_reduce at key
  have hdet : (Manifold.pullback I 𝓘(ℝ, Fin 4 → ℝ) (fun y => Quaternion.coordinates (q y))
      (Manifold.coordForm sphereForm) x) v = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        (Fin.cons (Quaternion.linearIsometryEquivTuple (q x))
          fun j => Quaternion.linearIsometryEquivTuple (d (v j))) := by
    show detForm (Matrix.vecCons (Quaternion.coordinates (q x))
      fun j => mvfderiv I (fun y => Quaternion.coordinates (q y)) x (v j)) = _
    simp only [hB]
    have h := Quaternion.detForm_coordinates (Fin.cons (q x) fun j => d (v j))
    refine Eq.trans (congrArg detForm (funext fun j => ?_)) (h.trans (congrArg _ (funext fun j =>
      ?_)))
    · cases j using Fin.cases <;> rfl
    · cases j using Fin.cases <;> rfl
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hdet, realCubicForm_apply, hθ, hθ, hθ,
    ← map_mul, ← map_mul, ← map_sub, ← map_mul, Quaternion.trace_toMatrix, key]
  rw [show ((2 * (-2 * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (Quaternion.linearIsometryEquivTuple (q x))
        fun j => Quaternion.linearIsometryEquivTuple (d (v j)))) : ℝ) : ℂ) =
    (2 * (-2 * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (Quaternion.linearIsometryEquivTuple (q x))
        fun j => Quaternion.linearIsometryEquivTuple (d (v j))))) • (1 : ℂ) by
    rw [Complex.real_smul, mul_one], map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Periods for `SL(2, ℂ)`.** -/
theorem exists_cubicPeriod_eq_of_two (g : GaugeTransformation I M (specialLinearMker 2))
    {z : Manifold.SmoothSimplex I M 3 →₀ ℤ} (hz : Manifold.chainBoundary 2 z = 0) :
    ∃ k : ℤ, cubicPeriod g z = k * (24 * π ^ 2 : ℂ) := by
  have hd : ∀ x, (g x).det ≠ 0 := fun x => by rw [g.det_eq_one]; exact one_ne_zero
  let q : M → ℍ[ℝ] := fun x => unitColumn (g x)
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q := fun x =>
    (contDiffAt_unitColumn (hd x)).contMDiffAt.comp x (g.smooth' x)
  have hq1 : ∀ x, ‖q x‖ = 1 := fun x => norm_unitColumn (hd x)
  let K := g.compMap (fun Y => Quaternion.toMatrixCLM (unitColumn Y))
    (fun x => Quaternion.toMatrixCLM.contDiff.contDiffAt.comp (g x) (contDiffAt_unitColumn (hd x)))
    fun x => by
      show (Quaternion.toMatrix (q x)).det = 1
      rw [Quaternion.det_toMatrix, Quaternion.normSq_eq_norm_mul_self, hq1]
      simp
  have hT : ∀ x, ((K.invSL.mulSL g) x).BlockTriangular id := by
    intro x i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    show ((Quaternion.toMatrix (unitColumn (g x))).adjugate * g x) 1 0 = 0
    rw [adjugate_toMatrix, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.toMatrix_apply]
    apply Complex.ext <;> simp [unitColumn] <;> rw [columnQuaternionCLM_apply] <;> ring
  have hsum : cubicPeriod g z = cubicPeriod K z := by
    rw [← cubicPeriod_congr_fun (g := K.mulSL (K.invSL.mulSL g)) (g' := g) (fun x => ?_) z,
      cubicPeriod_mulSL _ _ hz,
      cubicPeriod_of_blockTriangular Function.injective_id _ hT, add_zero]
    show K x * ((K x).adjugate * g x) = g x
    rw [← mul_assoc, K.mul_adjugate_self, one_mul]
  obtain ⟨m, hm⟩ := Manifold.exists_chainIntegral_sphereForm_eq
    (ι := fun x => Quaternion.coordinates (q x))
    (Quaternion.coordinates.contMDiff.comp hq) (fun x => by
      have h : Quaternion.normSq (q x) = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self, hq1, mul_one]
      rw [Quaternion.normSq_def'] at h
      simp [Fin.sum_univ_four, Quaternion.coordinates, Quaternion.linearIsometryEquivTuple_apply,
        h])
    z hz
  refine ⟨-m, ?_⟩
  rw [hsum]
  have hL : ∀ L : ℂ →L[ℝ] ℝ, Manifold.chainIntegral I (realCubicForm L K) z =
      -12 * L 1 * (m * (2 * π ^ 2)) := fun L => by
    rw [realCubicForm_toMatrix L hq hq1 K fun _ => rfl, Manifold.chainIntegral_const_smul, hm]
    ring
  refine Complex.ext ((hL Complex.reCLM).trans ?_) ((hL Complex.imCLM).trans ?_)
  · simp [← Complex.ofReal_pow]; ring
  · simp [← Complex.ofReal_pow]

end Gauge

end
