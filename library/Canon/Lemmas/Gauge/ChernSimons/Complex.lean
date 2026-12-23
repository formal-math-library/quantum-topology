/-
The integral of the complex Chern–Simons three-form: unitary groups and constant connections on
the three-torus.
-/
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Gauge.ChernSimons.Euclidean

/-!
# The integral of the complex Chern–Simons form

For a connection `A` with values in complex matrices, the form
`trace (A ∧ dA + κ A ∧ A ∧ A)` has complex values (`Gauge.Connection.csFormOf` for the functional
`Gauge.traceCLM`).

* `Manifold.integral_ofRealCLM_comp`: the integral of a real form, read as a complex form, is
  the integral of the real form.
* `Gauge.integral_csFormOf_traceCLM_of_le_unitaryGroup`: for a group of unitary matrices the
  integral of the complex form is the real number `∫ Re trace (A ∧ dA + κ A ∧ A ∧ A)`.
* `Gauge.integral_csFormOf_flatTorusLinear`: for the connection `X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with
  constant coefficients on the flat torus `ℝ³ / ℤ³` the integral of
  `τ (A ∧ dA + κ A ∧ A ∧ A)` is `3 κ τ (X₀ (X₁ X₂ - X₂ X₁))`, for every trace functional `τ`.
* `Gauge.trace_su2Linear_single`, `Gauge.trace_cubic_smul`: the complex trace of
  `I (J K - K J)` for the standard basis of the Lie algebra of `SU(2)` is `-4`, and the trace of
  `X (Y Z - Z Y)` is homogeneous of degree three.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The integral of a real form, read as a form with complex values, is the integral of the
real form.  No hypothesis on the form is needed. -/
theorem integral_ofRealCLM_comp (o : Orientation I M) {k : ℕ}
    (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    integral I o (fun x => Complex.ofRealCLM.compContinuousAlternatingMap (η x)) =
      ((integral I o η : ℝ) : ℂ) := by
  by_cases h : k = Module.finrank ℝ E
  · unfold integral
    rw [dif_pos h, dif_pos h]
    have key : ∀ (a : E → ℝ) (f : E → ℝ) (s : Set E) (μ : Measure E),
        ∫ y in s, a y • ((f y : ℝ) : ℂ) ∂μ = ((∫ y in s, a y • f y ∂μ : ℝ) : ℂ) := by
      intro a f s μ
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp
    refine Eq.trans (finsum_congr fun c => ?_)
      (AddMonoidHom.map_finsum_of_injective Complex.ofRealHom.toAddMonoidHom
        Complex.ofReal_injective _).symm
    exact key _ _ _ _
  · unfold integral
    rw [dif_neg h, dif_neg h, Complex.ofReal_zero]

end Manifold

namespace Gauge

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

section Unitary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- **Unitary groups.**  For a group `G` of unitary matrices, such as `SU(n)`, the integral of
the complex form `trace (A ∧ dA + κ A ∧ A ∧ A)` is the real number
`∫ Re trace (A ∧ dA + κ A ∧ A ∧ A)`. -/
theorem integral_csFormOf_traceCLM_of_le_unitaryGroup
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (o : Manifold.Orientation I M) (κ : ℝ)
    (A : Connection I M G) :
    Manifold.integral I o (A.csFormOf (traceCLM n) κ) =
      ((Manifold.integral I o (A.csForm κ) : ℝ) : ℂ) := by
  rw [← Manifold.integral_ofRealCLM_comp]
  exact congrArg (Manifold.integral I o)
    (funext fun x => A.csFormOf_traceCLM_of_le_unitaryGroup hG κ x)

end Unitary

section Torus

open Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pull-back of the form `τ (A ∧ dA + κ A ∧ A ∧ A)` of a connection on the torus is the
form of the pulled back connection. -/
theorem Connection.pullback_csFormOf {d : ℕ} {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (κ : ℝ) (A : Connection (𝓡 d) (FlatTorus d) G) :
    FlatTorus.pullback (A.csFormOf τ κ) = A.pullbackFlatTorus.csFormOf τ κ := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v]
  refine (Connection.csFormOf_apply hτ κ A (FlatTorus.proj z) (v 0) (v 1) (v 2)).trans ?_
  refine Eq.trans ?_
    (Connection.csFormOf_apply hτ κ A.pullbackFlatTorus z (v 0) (v 1) (v 2)).symm
  rw [A.extDeriv_pullbackFlatTorus z (v 1) (v 2), A.extDeriv_pullbackFlatTorus z (v 0) (v 2),
    A.extDeriv_pullbackFlatTorus z (v 0) (v 1)]
  rfl

variable (Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
  (hΛ : ∀ v, Λ v ∈ lieAlgebra G)

/-- The form `τ (A ∧ dA + κ A ∧ A ∧ A)` of the connection with constant coefficients `Λ` over
`ℝ³` has on `u`, `v`, `w` the value `3 κ τ (Λ u (Λ v Λ w - Λ w Λ v))`. -/
theorem Connection.csFormOf_ofContDiff_const_apply {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (κ : ℝ) (z u v w : EuclideanSpace ℝ (Fin 3)) :
    (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).csFormOf τ κ z
        ![u, v, w] =
      (3 * κ) • τ (Λ u * (Λ v * Λ w - Λ w * Λ v)) := by
  have h0 : ∀ a b : EuclideanSpace ℝ (Fin 3),
      Manifold.extDeriv (𝓡 3)
        (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).toFun z
          ![a, b] = 0 := by
    intro a b
    refine (Connection.extDeriv_ofContDiff_apply (G := G) (fun _ => Λ) contDiff_const
      (fun _ v => hΛ v) z a b).trans ?_
    simp
  refine (Connection.csFormOf_apply hτ κ _ z u v w).trans ?_
  rw [h0, h0, h0, mul_zero, mul_zero, mul_zero, sub_zero, add_zero, map_zero, zero_add]
  rfl

/-- **Constant connections on the three-torus.**  For the connection
`A = X₀ dx₀ + X₁ dx₁ + X₂ dx₂` with constant coefficients on the flat torus `ℝ³ / ℤ³`, the
integral of `τ (A ∧ dA + κ A ∧ A ∧ A)` is `3 κ τ (X₀ (X₁ X₂ - X₂ X₁))`. -/
theorem integral_csFormOf_flatTorusLinear [CompleteSpace F]
    {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (κ : ℝ) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.flatTorusLinear Λ hΛ).csFormOf τ κ) =
      (3 * κ) • τ (Λ (EuclideanSpace.single 0 1) *
        (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
          Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))) := by
  have hpb := (Connection.flatTorusLinear Λ hΛ).pullback_csFormOf hτ κ
  rw [Connection.pullbackFlatTorus_flatTorusLinear] at hpb
  have hconst : (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const
      (fun _ v => hΛ v)).csFormOf τ κ = fun _ =>
      (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const
        (fun _ v => hΛ v)).csFormOf τ κ (0 : EuclideanSpace ℝ (Fin 3)) := by
    funext z
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [eq_vecCons_three v]
    exact (Connection.csFormOf_ofContDiff_const_apply Λ hΛ hτ κ z _ _ _).trans
      (Connection.csFormOf_ofContDiff_const_apply Λ hΛ hτ κ 0 _ _ _).symm
  have hc : Continuous (FlatTorus.pullback ((Connection.flatTorusLinear Λ hΛ).csFormOf τ κ)) := by
    rw [hpb, hconst]
    exact continuous_const
  rw [Manifold.integral_flatTorus_of_continuous 3 hc, hpb]
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 3),
      (Connection.ofContDiff (G := G) (fun _ => Λ) contDiff_const (fun _ v => hΛ v)).csFormOf τ κ
        z (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)) =
      (3 * κ) • τ (Λ (EuclideanSpace.single 0 1) *
        (Λ (EuclideanSpace.single 1 1) * Λ (EuclideanSpace.single 2 1) -
          Λ (EuclideanSpace.single 2 1) * Λ (EuclideanSpace.single 1 1))) := by
    intro z
    rw [single_eq_vecCons]
    exact Connection.csFormOf_ofContDiff_const_apply Λ hΛ hτ κ z _ _ _
  refine (setIntegral_congr_fun (Manifold.measurableSet_unitCube 3) fun z _ => hpt z).trans ?_
  rw [setIntegral_const, measureReal_def, Manifold.volume_unitCube, ENNReal.toReal_one, one_smul]

end Torus

section SU2

/-- The trace of `X (Y Z - Z Y)` for three matrices of the Lie algebra of `SU(2)`: it is `-4`
times the determinant of their coordinates, a real number. -/
theorem trace_su2Mat_triple (a b c a' b' c' a'' b'' c'' : ℝ) :
    (SU2Rep.su2Mat a b c * (SU2Rep.su2Mat a' b' c' * SU2Rep.su2Mat a'' b'' c'' -
        SU2Rep.su2Mat a'' b'' c'' * SU2Rep.su2Mat a' b' c')).trace =
      ((-4 * (a * (b' * c'' - c' * b'') + b * (c' * a'' - a' * c'') +
        c * (a' * b'' - b' * a'')) : ℝ) : ℂ) := by
  rw [su2Mat_commutator, SU2Rep.su2Mat_mul]
  simp [SU2Rep.su2Mat, Matrix.trace_fin_two]
  ring

/-- The trace of `I (J K - K J)` for the standard basis `I`, `J`, `K` of the Lie algebra of
`SU(2)` is `-4`. -/
theorem trace_su2Linear_single :
    (su2Linear (EuclideanSpace.single 0 1) *
      (su2Linear (EuclideanSpace.single 1 1) * su2Linear (EuclideanSpace.single 2 1) -
        su2Linear (EuclideanSpace.single 2 1) * su2Linear (EuclideanSpace.single 1 1))).trace =
      -4 := by
  simp only [su2Linear_apply]
  rw [trace_su2Mat_triple]
  simp

/-- The trace of `X (Y Z - Z Y)` is homogeneous of degree three. -/
theorem trace_cubic_smul (c : ℂ) (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    ((c • X) * ((c • Y) * (c • Z) - (c • Z) * (c • Y))).trace =
      c ^ 3 * (X * (Y * Z - Z * Y)).trace := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, smul_eq_mul]
  ring

end SU2

end Gauge
