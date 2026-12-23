/-
Flat connections on the closed ball with trivial holonomy and arbitrary Chern–Simons value.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.FurtherTheory.BoundaryValues.ClosedBall
import Canon.Lemmas.FurtherTheory.BoundaryValues.PureGauge
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# Flat connections on the closed ball

Let `e` and `f` be the nilpotent matrices above and below the diagonal of `sl(2)`. For the map
`g = exp (s x₀ e) exp ((x₁ + 2) f) exp (x₂ e)` the connection `g⁻¹ dg` on the closed ball is flat
and has trivial holonomy, and its Chern–Simons value is a non-zero multiple of `s`. So the holonomy
does not determine the value of a flat connection on a manifold with boundary.

## Main statement

* `FurtherTheory.BoundaryValues.exists_ball_chernSimons`
-/

open Set Matrix MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.BoundaryValues

/-- The nilpotent matrix `e` above the diagonal. -/
def upperNilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The nilpotent matrix `f` below the diagonal. -/
def lowerNilpotent : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The map `x ↦ exp (s x₀ e) exp ((x₁ + 2) f) exp (x₂ e)` from the space to `SL(2)`. -/
def sweep (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 + (s * x 0) • upperNilpotent) * (1 + (x 1 + 2) • lowerNilpotent) * (1 + x 2 • upperNilpotent)

/-- The inverse of `sweep s`. -/
def sweepInv (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - x 2 • upperNilpotent) * (1 - (x 1 + 2) • lowerNilpotent) * (1 - (s * x 0) • upperNilpotent)

theorem one_add_smul_upperNilpotent (t : ℝ) : 1 + t • upperNilpotent = !![1, (t : ℂ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperNilpotent]

theorem one_sub_smul_upperNilpotent (t : ℝ) : 1 - t • upperNilpotent = !![1, -(t : ℂ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperNilpotent]

theorem one_add_smul_lowerNilpotent (t : ℝ) : 1 + t • lowerNilpotent = !![1, 0; (t : ℂ), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerNilpotent]

theorem one_sub_smul_lowerNilpotent (t : ℝ) : 1 - t • lowerNilpotent = !![1, 0; -(t : ℂ), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerNilpotent]

theorem sweepInv_mul_sweep (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sweepInv s x * sweep s x = 1 := by
  simp only [sweep, sweepInv, one_add_smul_upperNilpotent, one_sub_smul_upperNilpotent,
    one_add_smul_lowerNilpotent, one_sub_smul_lowerNilpotent, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem contDiff_sweep (s : ℝ) : ContDiff ℝ ∞ (sweep s) := by
  unfold sweep
  fun_prop

theorem contDiff_sweepInv (s : ℝ) : ContDiff ℝ ∞ (sweepInv s) := by
  unfold sweepInv
  fun_prop

/-- The form `g⁻¹ dg` for `g = sweep s`. -/
theorem gaugeCoeff_sweep_apply (s : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    gaugeCoeff (sweep s) (sweepInv s) x v =
      !![((s * v 0 * ((x 1 + 2) * (1 + (x 1 + 2) * x 2)) - v 1 * x 2 : ℝ) : ℂ),
          ((s * v 0 * (1 + (x 1 + 2) * x 2) ^ 2 - v 1 * x 2 ^ 2 + v 2 : ℝ) : ℂ);
        ((v 1 - s * v 0 * (x 1 + 2) ^ 2 : ℝ) : ℂ),
          ((v 1 * x 2 - s * v 0 * ((x 1 + 2) * (1 + (x 1 + 2) * x 2)) : ℝ) : ℂ)] := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 1 + (s * x 0) • upperNilpotent) _ x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_mul s).smul_const
      upperNilpotent).const_add 1
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 1 + (x 1 + 2) • lowerNilpotent) _ x :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.add_const 2).smul_const
      lowerNilpotent).const_add 1
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 1 + x 2 • upperNilpotent) _ x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const upperNilpotent).const_add 1
  have he : fderiv ℝ (sweep s) x v =
      (1 + (s * x 0) • upperNilpotent) * (1 + (x 1 + 2) • lowerNilpotent) *
          (v 2 • upperNilpotent) +
        ((1 + (s * x 0) • upperNilpotent) * (v 1 • lowerNilpotent) +
          (s * v 0) • upperNilpotent * (1 + (x 1 + 2) • lowerNilpotent)) *
            (1 + x 2 • upperNilpotent) :=
    congrArg (fun L => L v) ((h0.mul' h1).mul' h2).fderiv
  have hu : ∀ t : ℝ, t • upperNilpotent = !![0, (t : ℂ); 0, 0] := fun t => by
    simp [upperNilpotent]
  have hl : ∀ t : ℝ, t • lowerNilpotent = !![0, 0; (t : ℂ), 0] := fun t => by
    simp [lowerNilpotent]
  rw [gaugeCoeff, ContinuousLinearMap.comp_apply, he, ContinuousLinearMap.mul_apply']
  simp only [sweepInv, one_add_smul_upperNilpotent, one_sub_smul_upperNilpotent,
    one_add_smul_lowerNilpotent, one_sub_smul_lowerNilpotent]
  simp only [hu, hl, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The form `g⁻¹ dg` has values of trace zero. -/
theorem gaugeCoeff_sweep_mem_lieAlgebra (s : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    gaugeCoeff (sweep s) (sweepInv s) x v ∈
      Gauge.lieAlgebra (MonoidHom.mker (detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) := by
  rw [Gauge.mem_lieAlgebra_mker_det_fin_two_iff, gaugeCoeff_sweep_apply, Matrix.trace_fin_two]
  simp

/-- The value of `trace (X [Y, Z])` on the standard frame, for the form `g⁻¹ dg`. -/
theorem trace_gaugeCoeff_sweep (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (gaugeCoeff (sweep s) (sweepInv s) x (EuclideanSpace.single 0 1) *
      (gaugeCoeff (sweep s) (sweepInv s) x (EuclideanSpace.single 1 1) *
          gaugeCoeff (sweep s) (sweepInv s) x (EuclideanSpace.single 2 1) -
        gaugeCoeff (sweep s) (sweepInv s) x (EuclideanSpace.single 2 1) *
          gaugeCoeff (sweep s) (sweepInv s) x (EuclideanSpace.single 1 1))).trace =
      ((-(2 * s * (x 1 + 2)) : ℝ) : ℂ) := by
  simp only [gaugeCoeff_sweep_apply]
  simp [Matrix.trace_fin_two]
  ring

/-- The Chern–Simons form of a flat connection on three vectors. -/
theorem chernSimons_form_apply_of_isFlat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Gauge.Connection I M G} (hA : A.IsFlat) (x : M)
    (u v w : TangentSpace I x) :
    Gauge.chernSimons.form A x ![u, v, w] =
      -(A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])).trace := by
  rw [show Gauge.chernSimons.form A x = (2 / 3 - 1 : ℝ) • A.cubicFormOf (Gauge.traceCLM n) x from
      hA.csFormOf_eq (Gauge.traceCLM n) (2 / 3) x,
    ContinuousAlternatingMap.smul_apply, A.cubicFormOf_apply Gauge.traceCLM_mul_comm, smul_smul,
    Gauge.traceCLM_apply, show (2 / 3 - 1 : ℝ) * 3 = -1 by norm_num, neg_one_smul]

/-- The mean of the coefficient over the ball is positive. -/
theorem integral_ball_pos :
    0 < ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, 2 * (z 1 + 2) := by
  have hle : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, 2 ≤ 2 * (z 1 + 2) := fun z hz => by
    have h1 : |z 1| ≤ 1 := (PiLp.norm_apply_le z 1).trans (mem_ball_zero_iff.1 hz).le
    linarith [(abs_le.1 h1).1]
  have hint : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 3) => 2 * (z 1 + 2))
      (Metric.ball 0 1) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set
      Metric.ball_subset_closedBall
    fun_prop
  refine lt_of_lt_of_le (mul_pos two_pos ?_) (setIntegral_ge_of_const_le_real measurableSet_ball
    measure_ball_lt_top.ne hle hint)
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

/-- **Flat connections on the closed ball** with trivial holonomy take every real number as value
of the Chern–Simons functional. -/
theorem exists_ball_chernSimons :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : T2Space M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (o : Manifold.Orientation (𝓡∂ 3) M), ∀ c : ℝ,
      ∃ A : Gauge.Connection (𝓡∂ 3) M
          (MonoidHom.mker (detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)),
        A.IsFlat ∧ (∀ x₀, A.HasHolonomy x₀ 1) ∧ Gauge.chernSimons o A = c := by
  obtain ⟨M, _, _, _, _, _, _, o, f, hf, hint⟩ := exists_closedBall 2 ℂ
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, fun c => ?_⟩
  have hpos := integral_ball_pos
  set J := ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, 2 * (z 1 + 2)
  set s : ℝ := 8 * Real.pi ^ 2 * c / J
  have hg := contDiff_sweep s
  have hh := contDiff_sweepInv s
  have hG := gaugeCoeff_sweep_mem_lieAlgebra s
  have hhg := sweepInv_mul_sweep s
  have hgh : ∀ x, sweep s x * sweepInv s x = 1 := fun x => mul_eq_one_comm.1 (hhg x)
  set B := Gauge.Connection.ofContDiff (gaugeCoeff (sweep s) (sweepInv s))
    (contDiff_gaugeCoeff hg hh) hG
  have hA := isFlat_pureGauge hg hh hG hf hhg hgh
  have hB : B.IsFlat := isFlat_ofContDiff_gaugeCoeff hg hh hG hhg hgh
  refine ⟨pureGauge hg hh hG hf, hA, hasHolonomy_pureGauge hg hh hG hf hhg hgh, ?_⟩
  have hform : Gauge.chernSimons.form (pureGauge hg hh hG hf) =
      Manifold.pullback (𝓡∂ 3) (𝓡 3) f (Gauge.chernSimons.form B) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [Manifold.pullback_apply, Gauge.eq_vecCons_three v,
      Gauge.eq_vecCons_three (fun i => mfderiv (𝓡∂ 3) (𝓡 3) f x (![v 0, v 1, v 2] i))]
    exact (chernSimons_form_apply_of_isFlat hA x _ _ _).trans
      (chernSimons_form_apply_of_isFlat hB (f x) _ _ _).symm
  have hsmooth : Manifold.IsSmoothForm (𝓡 3) (Gauge.chernSimons.form B) :=
    Manifold.IsSmoothForm.clm_comp (L := fun _ => Gauge.traceCLM 2) contMDiff_const
      ((B.smooth'.wedgeOne _ B.smooth'.extDeriv).add
        ((B.smooth'.wedgeOne _ (B.smooth'.wedgeOne _ B.smooth')).const_smul (2 / 3)))
  have hval : ∀ z, Gauge.chernSimons.form B z (fun i => EuclideanSpace.single i (1 : ℝ)) =
      ((s * (2 * (z 1 + 2)) : ℝ) : ℂ) := fun z => by
    rw [Gauge.eq_vecCons_three (fun i => EuclideanSpace.single i (1 : ℝ))]
    refine (chernSimons_form_apply_of_isFlat hB z _ _ _).trans ?_
    refine (congrArg Neg.neg (trace_gaugeCoeff_sweep s z)).trans ?_
    push_cast
    ring
  rw [Gauge.chernSimons, hform, hint _ hsmooth]
  simp only [hval]
  rw [integral_complex_ofReal, integral_const_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hJ : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  push_cast [s]
  field_simp
  rfl

end FurtherTheory.BoundaryValues
