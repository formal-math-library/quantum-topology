/-
Obstructions along trajectories are paths of one-forms which solve the adjoint equation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GaugeObstruction
import Canon.Lemmas.FurtherProofs.Orbifold.Good.ObstructionDecay
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.TrajectoryEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Regular

/-!
# Obstructions along trajectories

An obstruction of the linearised equation along a trajectory of a regular slice term is a path of
coclosed one-forms.  It solves the adjoint equation and decays exponentially.  So it vanishes if the
trajectory does not depend on the time.  The gradient of a function has a product with the
obstruction: the integral of the derivatives of the function in its directions.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.eq_zero_of_isObstruction_const`: constant connections.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_norm_obstruction_le`: the decay.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.hasDerivAt_obstruction`: the adjoint equation.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.integral_inner_obstruction`: the products with
  the gradient of a function.
-/

open scoped Manifold Topology Quaternion NNReal RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (pathForm pathVelocity timeSlice)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {ψ : ℝ × N → FormSpace}

omit [I.Boundaryless] [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
/-- The derivative of the function along a line of connections. -/
theorem deriv_function_line (S : SliceTerm F) {w : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : F.IsConnection b) (hw : F.IsConnection w) :
    _root_.deriv (fun s : ℝ => S.function (b + s • w)) 0 = ∫ x, ⟪S.toFun b x, w x⟫ ∂T.volume := by
  have h1 := S.hasDerivAt_function 0 (hb.line hw)
  have h2 (x : N) : _root_.deriv (fun s : ℝ => (b + s • w) x) 0 = w x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul ℝ _)
  simp only [h2, zero_smul, add_zero] at h1
  exact h1.deriv

/-- **There are no obstructions at a connection which does not depend on the time.** -/
theorem eq_zero_of_isObstruction_const (hb : F.IsConnection b)
    (hψ : S.line.IsObstruction (pathForm fun _ => b) ψ) {C δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ p, ‖ψ p‖ ≤ C * Real.exp (-δ * |p.1|)) : ψ = 0 := by
  have hc := isConnection_of_isObstruction hψ
  have hu := hc.isSmooth_pair
  have h1 (t : ℝ) : HasDerivAt hu.path (S.hessian hb (hu.path t)) t :=
    (hu.hasDerivAt_path t).congr_deriv (hessian_path_of_isObstruction hb.path hψ hc t).symm
  have hn (t : ℝ) : ‖hu.path t‖ ≤ √(T.volume.real univ) * (|C| * Real.exp (-δ * |t|)) :=
    SmoothSection.norm_le _ (by positivity) fun x => (hc.norm_pair (t, x)).trans_le
      ((hd (t, x)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
  have h2 (c t : ℝ) : HasDerivAt (fun s => ⟪hu.path s, hu.path (c - s)⟫) 0 t := by
    refine ((h1 t).inner ℝ ((h1 (c - t)).scomp t ((hasDerivAt_id t).const_sub c))).congr_deriv ?_
    rw [neg_one_smul, inner_neg_right, S.isSymmetric_hessian]
    exact neg_add_cancel _
  have h3 (t : ℝ) : hu.path t = 0 := by
    have h4 : Tendsto (fun s => ⟪hu.path s, hu.path (t + t - s)⟫) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun s => √(T.volume.real univ) *
        (|C| * Real.exp (-δ * |s|)) * (√(T.volume.real univ) * |C|)) (fun s => ?_) ?_
      · refine (norm_inner_le_norm _ _).trans (mul_le_mul (hn s) ((hn _).trans ?_) (norm_nonneg _)
          (by positivity))
        refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg C) ?_) (by positivity)
        exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg (t + t - s)])
      · simpa using (((Real.tendsto_exp_atBot.comp (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg
          (neg_neg_of_pos hδ))).const_mul |C|).const_mul √(T.volume.real univ)).mul_const
            (√(T.volume.real univ) * |C|)
    have h5 := is_const_of_deriv_eq_zero (fun s => (h2 (t + t) s).differentiableAt)
      fun s => (h2 (t + t) s).deriv
    have h6 := tendsto_nhds_unique (tendsto_const_nhds.congr (h5 t)) h4
    rwa [add_sub_cancel_right, inner_self_eq_zero] at h6
  exact funext fun p => norm_eq_zero.1 ((hc.norm_pair p).symm.trans
    (norm_eq_zero.2 (DFunLike.congr_fun (h3 p.1) p.2)))

namespace IsTrajectory

variable {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (ha : S.IsTrajectory X Y a) (hE : Module.finrank ℝ E = 3)
include ha hE

/-- Obstructions along trajectories decay exponentially. -/
theorem exists_norm_obstruction_le (hS : S.IsRegular) (hψ : S.line.IsObstruction (pathForm a) ψ) :
    ∃ δ > 0, ∃ K : ℝ≥0, ∀ p, ‖ψ p‖ ≤ K * Real.exp (-δ * |p.1|) := by
  obtain ⟨δ, hδ, hd⟩ := (ha.hasNondegenerateEnds hE hS).exists_orderSize_obstruction_le
    ha.isFlowLine.isConnectionPath hψ
  refine ⟨δ, hδ, (hd 0).imp fun κ hκ p => ?_⟩
  have h3 := hκ p
  rw [MetricBundle.orderSize_zero, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul κ.coe_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  exact h3

/-- **The product of an obstruction with a gradient** is the integral of the derivatives of the
function. -/
theorem integral_inner_obstruction (hS : S.IsRegular)
    (hψ : S.line.IsObstruction (pathForm a) ψ) (R : SliceTerm F) :
    ∫ p, ⟪ψ p, R.line.toFun (pathForm a) p⟫ ∂T.cylinder.volume =
      ∫ t, _root_.deriv (fun s : ℝ => R.function (a t + s • timeSlice ψ t)) 0 := by
  have hc := isConnection_of_isObstruction hψ
  have hac := ha.isFlowLine.isConnectionPath
  obtain ⟨δ, hδ, κ, hκ⟩ := ha.exists_norm_obstruction_le hE hS hψ
  rw [R.integral_inner_line hac.isConnection_pathForm hc hδ hκ]
  exact integral_congr_ae (.of_forall fun t => (R.deriv_function_line (hac.isConnection t)
    (hc.isConnectionPath_timeSlice.isConnection t)).symm)

variable [ConnectedSpace N]

/-- **The adjoint equation.** -/
theorem hasDerivAt_obstruction (hψ : S.line.IsObstruction (pathForm a) ψ) (t : ℝ) :
    F.covDivergence (a t) (timeSlice ψ t) = 0 ∧ ∀ x, HasDerivAt (fun s => timeSlice ψ s x)
      (WithLp.toLp 2 fun i => F.covExtDeriv (a t) (timeSlice ψ t) (i + 1) (i + 2) x +
        S.deriv (a t) (timeSlice ψ t) x i) t := by
  have hc := isConnection_of_isObstruction hψ
  have h1 := ha.isFlowLine.isSolutionOn.apply_zero_eq_zero (ha.exists_norm_le hE) hψ
  obtain ⟨w, hw, rfl⟩ : ∃ w, F.IsConnectionPath w ∧ ψ = pathForm w :=
    ⟨timeSlice ψ, hc.isConnectionPath_timeSlice, funext fun p =>
      PiLp.ext (Fin.cases (h1 p) fun i => rfl)⟩
  exact hasDerivAt_of_hessian_path ha.isFlowLine.isConnectionPath hw
    (hessian_path_of_isObstruction ha.isFlowLine.isConnectionPath hψ hc t)

/-- Obstructions decay exponentially, as the velocity does.  If they are not zero, then the
trajectory depends on the time. -/
theorem exists_velocity_obstruction_le (hS : S.IsRegular)
    (hψ : S.line.IsObstruction (pathForm a) ψ) (hψ0 : ψ ≠ 0) :
    timeSlice ψ ≠ 0 ∧ (∃ t, a t ≠ a 0) ∧ ∃ C δ : ℝ, 0 < δ ∧
      (∀ t x, ‖pathVelocity a t x‖ ≤ C * Real.exp (-δ * |t|)) ∧
        ∀ t x, ‖timeSlice ψ t x‖ ≤ C * Real.exp (-δ * |t|) := by
  have h1 := ha.isFlowLine.isSolutionOn.apply_zero_eq_zero (ha.exists_norm_le hE) hψ
  obtain ⟨δ, hδ, κ, hκ⟩ := ha.exists_norm_obstruction_le hE hS hψ
  obtain ⟨ε, hε, C, hC⟩ := ha.exists_velocity_le
  have hexp {c c' d d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) (hc0 : 0 ≤ c') (t : ℝ) :
      c * Real.exp (-d * |t|) ≤ c' * Real.exp (-d' * |t|) := by
    refine mul_le_mul hc (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le hc0
    nlinarith [abs_nonneg t]
  refine ⟨fun h0 => hψ0 <| funext fun p => PiLp.ext <| Fin.cases (h1 p) fun i => congrArg
    (fun w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => w p.1 p.2 i) h0, ?_, max C κ, min ε δ,
    lt_min hε hδ, fun t x => (hC t x).trans (hexp (le_max_left _ _) (min_le_left _ _)
      (κ.2.trans (le_max_right _ _)) t), fun t x => ?_⟩
  · by_contra! hne
    obtain ⟨b, rfl⟩ : ∃ b, a = fun _ => b := ⟨a 0, funext hne⟩
    exact hψ0 (eq_zero_of_isObstruction_const (ha.isFlowLine.isConnectionPath.isConnection 0) hψ hδ
      hκ)
  · exact (InstantonKnot.norm_tailForm_le (ψ (t, x))).trans ((hκ (t, x)).trans
      (hexp (le_max_right _ _) (min_le_right _ _) (κ.2.trans (le_max_right _ _)) t))

end IsTrajectory

end FurtherProofs.Orbifold.SliceTerm
