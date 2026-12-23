/-
The parts of order zero of the Hessians along a trajectory over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Ends

/-!
# Terms along trajectories

The extended Hessian of a perturbed Chern-Simons function at a connection is the sum of one operator
of order one and of a term of order zero.  Along a trajectory the term depends continuously on the
time, and it tends to those of the limits.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.tendsto_limitTerm`: connections which converge uniformly.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_limitTerm`: **the terms along a
  trajectory.**
-/

open scoped Manifold Quaternion NNReal Topology BoundedContinuousFunction
open Set Module Filter MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Terms of connections which converge uniformly. -/
theorem SliceTerm.tendsto_limitTerm (S : SliceTerm F) (ha : ∀ t, F.IsConnection (a t))
    (hX : F.IsConnection X) {l : Filter ℝ} (hl : TendstoUniformly a X l) :
    Tendsto (fun t => S.limitTerm (ha t)) l (𝓝 (S.limitTerm hX)) := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_hessian_sub_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hl (ε / (2 * C)) (by positivity)] with t ht
  have h1 : ‖S.limitTerm (ha t) - S.limitTerm hX‖ ≤ C * (ε / (2 * C)) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
      rw [_root_.sub_apply, limitTerm_coe, limitTerm_coe, ← Completion.coe_sub,
        Completion.norm_coe, Completion.norm_coe, sub_sub_sub_cancel_right]
      exact h _ _ (ha t) hX _ (fun x => (dist_eq_norm' _ _).symm.trans_le (ht x).le) u
  rw [dist_eq_norm]
  refine h1.trans_lt ?_
  field_simp
  linarith

/-- A continuous function with limits at both ends is bounded. -/
private theorem exists_boundedContinuous {Z : Type*} [SeminormedAddCommGroup Z] {f : ℝ → Z}
    {x y : Z} (hf : Continuous f) (hx : Tendsto f atBot (𝓝 x)) (hy : Tendsto f atTop (𝓝 y)) :
    ∃ b : ℝ →ᵇ Z, (∀ t, b t = f t) ∧ Tendsto b atBot (𝓝 x) ∧ Tendsto b atTop (𝓝 y) := by
  obtain ⟨r, hr⟩ := eventually_atBot.1 (hx.norm.eventually_le_const (lt_add_one ‖x‖))
  obtain ⟨s, hs⟩ := eventually_atTop.1 (hy.norm.eventually_le_const (lt_add_one ‖y‖))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc r s) hf.continuousOn
  refine ⟨.ofNormedAddCommGroup f hf (max (max (‖x‖ + 1) (‖y‖ + 1)) C) fun t => ?_, fun _ => rfl,
    hx, hy⟩
  rcases le_total t r with h | h
  · exact (hr t h).trans ((le_max_left _ _).trans (le_max_left _ _))
  rcases le_total s t with h' | h'
  · exact (hs t h').trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hC t ⟨h, h'⟩).trans (le_max_right _ _)

end FurtherProofs.Orbifold

namespace FurtherProofs.Orbifold.SliceTerm.IsTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [T2Space N] [CompactSpace N] [I.Boundaryless] in
/-- The path is uniformly continuous. -/
private theorem tendstoUniformly_nhds (h : S.IsTrajectory X Y a) (t : ℝ) :
    TendstoUniformly a (a t) (𝓝 t) := by
  obtain ⟨δ, hδ, C, hC⟩ := h.exists_velocity_le
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Continuous.tendsto' (f := fun s => |C| * ‖s - t‖) (by fun_prop) t 0
    (by simp)).eventually_lt_const hε] with s hs x
  rw [dist_comm, dist_eq_norm]
  refine (convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun s => a s x) (fun r _ =>
    (h.isFlowLine.hasDerivAt r (mem_univ r) x).differentiableAt) (fun r _ => (hC r x).trans ?_)
      (mem_univ t) (mem_univ s)).trans_lt hs
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
  nlinarith [abs_nonneg r]

/-- **The terms of the Hessians along a trajectory** depend continuously on the time, and tend to
those of the limits. -/
theorem exists_limitTerm (h : S.IsTrajectory X Y a) (hE : finrank ℝ E = 3)
    (ha : ∀ t, F.IsConnection (a t)) (hX : F.IsConnection X) (hY : F.IsConnection Y) :
    ∃ b : ℝ →ᵇ Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs), (∀ t, b t = S.limitTerm (ha t)) ∧
        Tendsto b atBot (𝓝 (S.limitTerm hX)) ∧ Tendsto b atTop (𝓝 (S.limitTerm hY)) :=
  exists_boundedContinuous (continuous_iff_continuousAt.2 fun t =>
      S.tendsto_limitTerm ha (ha t) (h.tendstoUniformly_nhds t))
    (S.tendsto_limitTerm ha hX (h.tendstoUniformly_ends hE).1)
    (S.tendsto_limitTerm ha hY (h.tendstoUniformly_ends hE).2)

end FurtherProofs.Orbifold.SliceTerm.IsTrajectory
