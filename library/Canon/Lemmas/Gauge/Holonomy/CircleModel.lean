/-
A connection on the circle with holonomy a quarter turn, for the tests of holonomies.
-/
import Canon.Lemmas.Gauge.ChernSimons.SpecialLinear
import Canon.Lemmas.Gauge.PlaneConnection
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# A connection on the circle

The connection `(π/2) diag(i, -i) dt` on the circle `Manifold.FlatTorus 1`, the loop running once
around the circle, and the velocity of the loop, on which the connection has the value
`(π/2) diag(i, -i)`.
-/

namespace Gauge.HolonomyCircle

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

/-- The generator `(π/2) diag(i, -i)` of the rotation by a quarter turn. -/
def quarter : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.pi / 2 : ℝ) • !![Complex.I, 0; 0, -Complex.I]

/-- It lies in the Lie algebra of `SU(2)`. -/
theorem quarter_mem : quarter ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  obtain ⟨h1, h2⟩ :=
    (mem_lieAlgebra_specialUnitaryGroup_iff _).1 diagonal_I_mem_lieAlgebra_specialUnitaryGroup
  refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
  · rw [quarter, Matrix.conjTranspose_smul, h1, star_trivial, smul_neg]
  · rw [quarter, Matrix.trace_smul, h2, smul_zero]

/-- The connection `quarter dt` on the circle. -/
def circleConnection :
    Connection (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofPeriodic
    (fun _ => (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight quarter)
    contDiff_const (fun _ _ _ => rfl) fun z v => by
      obtain ⟨h1, h2⟩ := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 quarter_mem
      refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
      · change ((v 0) • quarter).conjTranspose = -((v 0) • quarter)
        rw [Matrix.conjTranspose_smul, h1, star_trivial, smul_neg]
      · change ((v 0) • quarter).trace = 0
        rw [Matrix.trace_smul, h2, smul_zero]

/-- The point of the circle with coordinate `t`. -/
def circlePoint (t : ℝ) : FlatTorus 1 := FlatTorus.proj (t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- The parametrisation is continuous. -/
theorem continuous_circlePoint : Continuous circlePoint :=
  FlatTorus.continuous_proj.comp (continuous_id.smul continuous_const)

/-- The loop running once around the circle. -/
def circleLoop : Path (circlePoint 0) (circlePoint 0) where
  toFun s := circlePoint s
  continuous_toFun :=
    continuous_circlePoint.comp continuous_subtype_val
  source' := rfl
  target' := by
    simp only [circlePoint]
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ⟨-1, ?_⟩
    fin_cases i
    simp

/-- The parametrisation is smooth. -/
theorem contMDiff_circlePoint : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ circlePoint :=
  (FlatTorus.contMDiff_proj ∞).comp (contDiff_id.smul contDiff_const).contMDiff

/-- The velocity of the parametrisation is the unit vector. -/
theorem mfderivWithin_circlePoint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) circlePoint (Icc 0 1) t (1 : ℝ) =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_mfderiv hu ((contMDiff_circlePoint t).mdifferentiableAt (by simp))]
  have he : HasFDerivAt (fun s : ℝ => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) t :=
    (ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt
  have h := mfderiv_comp (I' := 𝓡 1) t
    ((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero)
    he.hasMFDerivAt.mdifferentiableAt
  rw [he.hasMFDerivAt.mfderiv, FlatTorus.mfderiv_proj] at h
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) => L (1 : ℝ)) h).trans ?_
  exact one_smul ℝ _

/-- On the velocity of the loop the connection has the value `quarter`. -/
theorem connection_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleConnection (circlePoint t)
      ![mfderivWithin 𝓘(ℝ, ℝ) (𝓡 1) circlePoint (Icc 0 1) t (1 : ℝ)] = quarter := by
  rw [mfderivWithin_circlePoint ht]
  refine (Connection.ofPeriodic_apply _ _ _ _ _ _).trans ?_
  simp

/-- The exponential of the generator is `diag(i, -i)`. -/
theorem exp_quarter : NormedSpace.exp quarter = Matrix.diagonal ![Complex.I, -Complex.I] := by
  have h : quarter = Matrix.diagonal ![(Real.pi : ℂ) / 2 * Complex.I,
      -((Real.pi : ℂ) / 2 * Complex.I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quarter, Complex.real_smul]
  rw [h, Matrix.exp_diagonal]
  congr 1
  funext i
  have e1 : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    simp
  fin_cases i <;> simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_neg, e1, Complex.inv_I]

/-- The exponential of the opposite of the generator is `diag(-i, i)`. -/
theorem exp_neg_quarter :
    NormedSpace.exp (-quarter) = Matrix.diagonal ![-Complex.I, Complex.I] := by
  rw [Matrix.exp_neg, exp_quarter]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end

end Gauge.HolonomyCircle
