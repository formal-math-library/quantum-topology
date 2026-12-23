/-
Parallel sections, energy and the adjoint equation along gradient lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.TimeSeparation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.FlowLines

/-!
# Gradient lines and their velocity

Let the velocity of a gradient line of the perturbed Chern-Simons function decay.  Then the line has
finite energy, and a bounded solution of the adjoint of the linearised equation which is a multiple
of the velocity at all early times vanishes: its product with the velocity is constant there.  A
section which is parallel for the connection at one time gives one which is parallel at all times.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.eq_zero_of_eventually_eq_smul_velocity`: the
  adjoint equation.
* `FurtherProofs.Orbifold.SliceTerm.IsFlowLine.exists_covForm_eq_zero`: parallel sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.integrable_sliceEnergy`: the energy.
-/

open scoped Manifold Topology Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (integrable_exp_neg_mul_abs pathForm pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {a w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Solutions of the adjoint equation which are multiples of the velocity** at all early times
vanish. -/
theorem SliceTerm.IsFlowLine.eq_zero_of_eventually_eq_smul_velocity [T2Space N]
    (ha : S.IsFlowLine univ a) (h0 : ∀ x, Tendsto (fun t => pathVelocity a t x) atBot (𝓝 0)) {C : ℝ}
    (hw : F.IsConnectionPath w) (hC : ∀ t x, ‖w t x‖ ≤ C)
    (heq : ∀ t x, HasDerivAt (fun s => w s x) (WithLp.toLp 2 fun i =>
      F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + S.deriv (a t) (w t) x i) t)
    (hr : ∀ᶠ t in atBot, ∃ r : ℝ, w t = r • pathVelocity a t) : w = 0 := by
  obtain ⟨τ, hτ⟩ := eventually_atBot.1 hr
  choose! r hr using hτ
  have hv := ha.isConnectionPath.velocity.isConnection
  have h1 (t : ℝ) (ht : t ≤ τ) (x : N) : HasDerivAt (fun s => w s x)
      (r t • WithLp.toLp 2 fun i => F.covExtDeriv (a t) (pathVelocity a t) (i + 1) (i + 2) x +
        S.deriv (a t) (pathVelocity a t) x i) t := by
    refine (heq t x).congr_deriv (PiLp.ext fun i => ?_)
    show F.covExtDeriv (a t) (w t) (i + 1) (i + 2) x + S.deriv (a t) (w t) x i = r t • (_ + _)
    rw [hr t ht, QuaternionBundle.covExtDeriv_smul ((hv t).1.isDiffAt x),
      S.deriv_smul _ (ha.isConnectionPath.isConnection t) (hv t), smul_add]
    rfl
  have h2 : w (τ - 1) = 0 := by
    funext x
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) _).2 fun ℓ => ?_
    have h3 (s : ℝ) (hs : s < τ) :
        HasDerivAt (fun s => ℓ (w s x) * ℓ (pathVelocity a s x)) 0 s := by
      refine ((ℓ.hasFDerivAt.comp_hasDerivAt s (h1 s hs.le x)).mul (ℓ.hasFDerivAt.comp_hasDerivAt s
        (ha.hasDerivAt_velocity univ_mem x))).congr_deriv ?_
      simp only [Function.comp_apply, hr s hs.le, Pi.smul_apply, map_smul, map_neg, smul_eq_mul]
      ring
    have h4 : Tendsto (fun s => ℓ (w s x) * ℓ (pathVelocity a s x)) atBot (𝓝 0) := by
      refine bdd_le_mul_tendsto_zero' (‖ℓ‖ * C) (.of_forall fun s => ?_)
        (map_zero ℓ ▸ (ℓ.continuous.tendsto 0).comp (h0 x))
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC s x) (norm_nonneg ℓ))
    have h5 (s : ℝ) (hs : s < τ) := isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio
      (fun s hs => (h3 s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h3 s hs).deriv)
        (sub_one_lt τ) hs
    have h6 := tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_lt_atBot τ).mono h5)) h4
    refine pow_eq_zero_iff two_ne_zero |>.1 ?_
    calc ℓ (w (τ - 1) x) ^ 2 = r (τ - 1) * (ℓ (w (τ - 1) x) * ℓ (pathVelocity a (τ - 1) x)) := by
          simp only [hr (τ - 1) (sub_one_lt τ).le, Pi.smul_apply, map_smul, smul_eq_mul]
          ring
      _ = 0 := by rw [h6, mul_zero]
  exact funext fun t => SliceTerm.eqOn_zero_of_adjoint ordConnected_univ ha.isConnectionPath hw
    (φ := fun _ => 1) (K := 1) (fun _ _ => by simp) (fun t _ x => by simpa using heq t x)
      (mem_univ _) h2 t (mem_univ t)

/-- **Parallel sections at one time** of a gradient line: there is a section which is parallel at
all times. -/
theorem SliceTerm.IsFlowLine.exists_covForm_eq_zero [T2Space N] (ha : S.IsFlowLine univ a) {t₀ : ℝ}
    {φ : N → ℍ[ℝ]} (hφ : F.IsSmooth φ) (hφ' : ∀ x, (φ x).re = 0) (h0 : F.covForm (a t₀) φ = 0) :
    ∃ ψ, F.IsSmooth ψ ∧ (∀ x, (ψ x).re = 0) ∧ (∀ x, ‖ψ x‖ = ‖φ x‖) ∧
      ∀ t, F.covForm (a t) ψ = 0 := by
  have hs (t : ℝ) : F.HasSymmetries (a t) (S.toFun (a t))
      (∑' _ : Unit, ‖(1 : ℝ)‖₊ * S.majorant.bound) := by
    simpa using F.hasSymmetries_tsum (ι := Unit) (fun _ => S) (c := fun _ => 1) .of_finite
      (ha.isConnectionPath.isConnection t)
  have he (t : ℝ) (x : N) (i : Fin 3) :
      F.cylinder.selfDualCurvature (pathForm a) i (t, x) + S.toFun (a t) x i = 0 := by
    rw [ha.isConnectionPath.selfDualCurvature_pathForm, ha.velocity_eq (mem_univ t), PiLp.neg_apply,
      S.gradient_apply]
    abel
  obtain ⟨ψ, h1, h2, h3, h4⟩ := ha.isConnectionPath.isConnection_pathForm.exists_covForm_eq_zero
    isOpen_univ ordConnected_univ (q := fun t => S.toFun (a t)) (fun t _ => ⟨_, .of_forall hs⟩)
    (fun t _ => he t) (mem_univ t₀) ⟨hφ, .of_compactSpace _, hφ'⟩ h0
  -- the section does not depend on the time
  have h5 (x : N) (t : ℝ) : ψ (0, x) = ψ (t, x) := by
    have h6 (s : ℝ) : HasDerivAt (fun s => ψ (s, x)) 0 s := by
      have h7 : F.cylinder.deriv 0 ψ (s, x) + ⁅(0 : ℍ[ℝ]), ψ (s, x)⁆ = 0 :=
        congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v 0) (h4 (s, x) (mem_univ s))
      rw [Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero] at h7
      exact (MetricBundle.hasDerivAt_cylinder (h1.isDiffAt (s, x))).congr_deriv h7
    exact is_const_of_deriv_eq_zero (fun s => (h6 s).differentiableAt) (fun s => (h6 s).deriv) 0 t
  refine ⟨fun x => ψ (0, x), h1.slice 0, fun x => h2 _, fun x => h3 _, fun t => ?_⟩
  rw [funext fun x => h5 x t]
  refine funext fun x => PiLp.ext fun i => ?_
  rw [QuaternionBundle.covForm_apply, ← MetricBundle.cylinder_deriv_succ (h1.isDiffAt (t, x))]
  exact congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v i.succ) (h4 (t, x) (mem_univ t))

/-- Paths whose velocity decays have finite energy. -/
theorem QuaternionBundle.IsConnectionPath.integrable_sliceEnergy (ha : F.IsConnectionPath a)
    {C δ : ℝ} (hδ : 0 < δ) (hv : ∀ t x, ‖pathVelocity a t x‖ ≤ C * Real.exp (-δ * |t|)) :
    Integrable (F.sliceEnergy (pathForm a)) := by
  have h1 (t : ℝ) : F.sliceEnergy (pathForm a) t = ∫ y, ‖pathVelocity a t y‖ ^ 2 ∂T.volume :=
    integral_congr_ae (ae_of_all _ fun y => by
      simp only [ha.curvature_pathForm_zero, PiLp.norm_sq_eq_of_L2])
  refine ((integrable_exp_neg_mul_abs hδ).const_mul (T.volume.real univ * C ^ 2)).mono'
    ha.isConnection_pathForm.continuous_sliceEnergy.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h2 (y : N) : ‖‖pathVelocity a t y‖ ^ 2‖ ≤ C ^ 2 * Real.exp (-δ * |t|) := by
    have h3 : Real.exp (-δ * |t|) ^ 2 ≤ Real.exp (-δ * |t|) :=
      pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t]))
        two_ne_zero
    rw [norm_pow, norm_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hv t y) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_left h3 (sq_nonneg C)))
  rw [h1]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ h2)).trans_eq (by ring)

end FurtherProofs.Orbifold
