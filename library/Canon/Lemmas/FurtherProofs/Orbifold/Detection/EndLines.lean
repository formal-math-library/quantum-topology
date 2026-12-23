/-
Paths of connections on an end which run against the gradient of a perturbation that is switched on.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Velocity
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.StripGain
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.FlowLines

/-!
# Solutions on an end

On an end a solution of the perturbed equation of anti-self-duality is a path of connections which
runs against the gradient of the Chern-Simons function with a multiple of the perturbation.  The
factor depends on the time and is one at late times.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsEndLine`: such paths.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsEndLine.eq_of_isGaugeEquivalent`: at late times no gauge
  class comes twice.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnectionPath.isOpen_linearIndependent`: the times
  at which two paths of one-forms are independent are an open set.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [CompactSpace N]
  {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {a c : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- Paths of one-forms are continuously differentiable in the mean. -/
theorem MetricBundle.IsSmooth.contDiff_path {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V} {u : ℝ × N → V}
    (hu : G.cylinder.IsSmooth u) : ContDiff ℝ 1 hu.path := by
  refine contDiff_one_iff_deriv.2 ⟨fun t => (hu.hasDerivAt_path t).differentiableAt, ?_⟩
  rw [show _root_.deriv hu.path = hu.cylinder_deriv_zero.path from
    funext fun t => (hu.hasDerivAt_path t).deriv]
  exact continuous_iff_continuousAt.2 fun t =>
    (hu.cylinder_deriv_zero.hasDerivAt_path t).continuousAt

/-- The times at which two paths of one-forms are linearly independent are an open set. -/
theorem QuaternionBundle.IsConnectionPath.isOpen_linearIndependent (ha : F.IsConnectionPath a)
    (hc : F.IsConnectionPath c) : IsOpen {t | LinearIndependent ℝ ![a t, c t]} := by
  have h1 : Continuous fun t => ![ha.isSmooth.path t, hc.isSmooth.path t] :=
    continuous_pi (Fin.cases ha.isSmooth.contDiff_path.continuous (Fin.cases
      hc.isSmooth.contDiff_path.continuous fun i => i.elim0))
  have h2 := (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (ι := Fin 2)
    (E := SmoothSection F.forms)).preimage h1
  convert h2 using 1
  ext t
  simp only [mem_ofPred_eq, mem_preimage, LinearIndependent.pair_iff]
  exact forall₂_congr fun r s => imp_congr_left ⟨fun h => DFunLike.ext _ _ fun x => congrFun h x,
    fun h => funext fun x => DFunLike.congr_fun h x⟩

end Path

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {φ : ℝ → ℝ}
  {ε ε' : ℝ} {a a' w : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {b b' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t t' : ℝ}

/-- On the end of the times with `1 / 4 < ε * t` the path `a` runs against the gradient of the
Chern-Simons function with the perturbation times `φ (ε * t)`, and it tends to the critical
connection `b`. -/
structure SliceTerm.IsEndLine (S : SliceTerm F) (φ : ℝ → ℝ) (ε : ℝ)
    (a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  isConnectionPath : F.IsConnectionPath a
  velocity_eq (t : ℝ) (x : N) :
    1 / 4 < ε * t → pathVelocity a t x = -(φ (ε * t) • S).gradient (a t) x
  isCritical : S.IsCritical b
  exists_norm_sub_le (η : ℝ) : 0 < η → ∃ R, ∀ t, R ≤ ε * t → ∀ x, ‖a t x - b x‖ ≤ η
  exists_norm_velocity_le (η : ℝ) : 0 < η → ∃ R, ∀ t, R ≤ ε * t → ∀ x, ‖pathVelocity a t x‖ ≤ η

/-- The gradient with the perturbation itself. -/
theorem one_smul_gradient (a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ((1 : ℝ) • S).gradient a = S.gradient a := by
  funext x
  refine PiLp.ext fun i => ?_
  show _ + (1 : ℝ) • S.toFun a x i = _ + _
  rw [one_smul]

/-- The late times on an end are an interval. -/
theorem ordConnected_le_mul (hε : ε * ε = 1) (r : ℝ) : {t | r ≤ ε * t}.OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;> simp only [mem_ofPred_eq] at hx hy ⊢ <;>
    linarith [hz.1, hz.2]

namespace SliceTerm.IsEndLine

variable (h : S.IsEndLine φ ε a b) (hφ : ∀ t, 1 ≤ t → φ t = 1)
include h hφ

/-- At late times the path is a gradient line. -/
theorem isFlowLine : S.IsFlowLine {t | 1 ≤ ε * t} a := by
  refine ⟨h.isConnectionPath, fun t ht x => ?_⟩
  have h1 := h.velocity_eq t x (lt_of_lt_of_le (by norm_num) ht)
  rw [hφ _ ht, one_smul_gradient] at h1
  exact h1 ▸ (MetricBundle.hasDerivAt_cylinder
    (h.isConnectionPath.isSmooth.isDiffAt (t, x))).differentiableAt.hasDerivAt

variable [CompactSpace N] [T2Space N] (hε : ε * ε = 1)
include hε

/-- Late times of one gauge class are equal, if the path is not constant there. -/
theorem eq_of_isGaugeEquivalent (h0 : ∀ t, 1 ≤ ε * t → S.gradient (a t) ≠ 0) (ht : 1 ≤ ε * t)
    (ht' : 1 ≤ ε * t') (h1 : F.IsGaugeEquivalent (a t) (a t')) : t = t' := by
  by_contra hne
  wlog hle : 0 ≤ ε * (t' - t) generalizing t t'
  · exact this ht' ht h1.symm (Ne.symm hne) (by linarith [mul_sub ε t t', mul_sub ε t' t])
  obtain ⟨u, hu, hu'⟩ := h1
  have hf := h.isFlowLine hφ
  have h2 : EqOn (fun s => F.gaugeTransform u (a (s + t))) (fun s => a (s + t')) {s | 0 ≤ ε * s} :=
    (((hf.comp_add t).gaugeTransform hu).mono fun s (hs : 0 ≤ ε * s) => by
      show 1 ≤ ε * (s + t)
      linarith [mul_add ε s t]).eqOn_of_eq (ordConnected_le_mul hε 0)
        ((hf.comp_add t').mono fun s (hs : 0 ≤ ε * s) => by
          show 1 ≤ ε * (s + t')
          linarith [mul_add ε s t']) (t₀ := 0) (by simp) (by simpa using hu')
  refine h0 t ht (funext fun x => norm_eq_zero.1 (le_antisymm
    (le_of_forall_pos_le_add fun η hη => ?_) (norm_nonneg _)))
  -- the gradient has the same norm at later and later times
  have h3 (n : ℕ) : ‖S.gradient (a t) x‖ = ‖S.gradient (a (n * (t' - t) + t)) x‖ := by
    induction n with
    | zero => simp
    | succ n hn =>
      have h4 := h2 (x := n * (t' - t)) (by
        show 0 ≤ ε * (n * (t' - t))
        rw [mul_left_comm]
        positivity)
      beta_reduce at h4
      rw [hn, show ((n + 1 : ℕ) : ℝ) * (t' - t) + t = n * (t' - t) + t' by push_cast; ring, ← h4,
        S.norm_gradient_gaugeTransform (h.isConnectionPath.isConnection _) hu]
  obtain ⟨R, hR⟩ := h.exists_norm_velocity_le η hη
  have hpos : 0 < ε * (t' - t) := lt_of_le_of_ne hle fun h4 => hne (by
    rcases mul_eq_zero.1 h4.symm with h5 | h5
    · simp [h5] at hε
    · linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge ((R - ε * t) / (ε * (t' - t)))
  rw [div_le_iff₀ hpos] at hn
  have h5 := hR (n * (t' - t) + t) (by
    rw [mul_add, mul_left_comm]
    linarith) x
  have h6 : 1 ≤ ε * (n * (t' - t) + t) := by
    rw [mul_add, mul_left_comm]
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hle
    linarith
  rw [show pathVelocity a (n * (t' - t) + t) x = _ from (hf.hasDerivAt _ h6 x).deriv, norm_neg,
    ← h3] at h5
  linarith

end SliceTerm.IsEndLine

end Line

end FurtherProofs.Orbifold
