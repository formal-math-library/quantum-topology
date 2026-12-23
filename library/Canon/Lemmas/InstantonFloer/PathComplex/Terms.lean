/-
The terms of order zero along a path of connections over an orbifold which converges at both ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitOperators

/-!
# The terms along a path of connections

A path of connections over an orbifold that tends uniformly to two connections is a continuous
function of the times, also of the infinite ones.  So are the parts of order zero of the extended
Hessians along it.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsEndedPath`: the paths of connections with their two
  limits.
* `FurtherProofs.Orbifold.finiteTimes`: a function of all times at the finite ones.
* `FurtherProofs.Orbifold.SliceTerm.pathTerm`: the terms along a path with its limits.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.continuous_limitTerm`: the terms of connections that depend
  continuously on a parameter.
* `FurtherProofs.Orbifold.QuaternionBundle.isEndedPath`: paths that converge at both ends.
-/

open scoped Manifold ContDiff Quaternion Topology BoundedContinuousFunction
open Set Filter UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (F) in
/-- The connections `a t` are a smooth path over an orbifold, which tends uniformly to `a ⊥` and
`a ⊤` at its two ends. -/
structure QuaternionBundle.IsEndedPath (a : EReal → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  isConnectionPath : F.IsConnectionPath fun t : ℝ => a t
  isConnection (p : EReal) : F.IsConnection (a p)
  tendstoUniformly (p : EReal) : TendstoUniformly a (a p) (𝓝 p)

/-- A path of connections is uniformly continuous. -/
theorem QuaternionBundle.IsConnectionPath.tendstoUniformly [CompactSpace N]
    (ha : F.IsConnectionPath a) (t : ℝ) : TendstoUniformly a (a t) (𝓝 t) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 : Continuous fun p : ℝ × N => ‖a t p.2 - a p.1 p.2‖ :=
    ((ha.isConnection t).path.isSmooth.sub ha.isSmooth).continuous_norm
  have h2 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun s x => ‖a t x - a s x‖ < ε) fun x _ =>
      h1.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  simpa only [dist_eq_norm, mem_univ, true_imp_iff] using h2

/-- A path of connections that tends uniformly to two connections, together with them. -/
theorem QuaternionBundle.isEndedPath [CompactSpace N]
    {a : EReal → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath fun t : ℝ => a t)
    (hX : F.IsConnection (a ⊥)) (hY : F.IsConnection (a ⊤))
    (h₀ : TendstoUniformly (fun t : ℝ => a t) (a ⊥) atBot)
    (h₁ : TendstoUniformly (fun t : ℝ => a t) (a ⊤) atTop) : F.IsEndedPath a where
  isConnectionPath := ha
  isConnection p := by
    induction p with
    | bot => exact hX
    | coe t => exact ha.isConnection t
    | top => exact hY
  tendstoUniformly p := by
    rw [Metric.tendstoUniformly_iff] at h₀ h₁ ⊢
    intro ε hε
    induction p with
    | bot =>
      rw [← nhdsNE_sup_pure, eventually_sup, EReal.nhdsWithin_bot, eventually_map]
      exact ⟨h₀ ε hε, eventually_pure.2 fun x => by simpa using hε⟩
    | coe t =>
      rw [← EReal.isOpenEmbedding_coe.map_nhds_eq, eventually_map]
      exact Metric.tendstoUniformly_iff.1 (ha.tendstoUniformly t) ε hε
    | top =>
      rw [← nhdsNE_sup_pure, eventually_sup, EReal.nhdsWithin_top, eventually_map]
      exact ⟨h₁ ε hε, eventually_pure.2 fun x => by simpa using hε⟩

end Paths

section Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **The terms** of connections that depend continuously on a parameter. -/
theorem SliceTerm.continuous_limitTerm (S : SliceTerm F) {Z : Type*} [TopologicalSpace Z]
    {a : Z → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : ∀ z, F.IsConnection (a z))
    (hc : ∀ z, TendstoUniformly a (a z) (𝓝 z)) : Continuous fun z => S.limitTerm (ha z) := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_limitTerm_sub_le
  refine continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.1 (hc z) (ε / (2 * C)) (by positivity)] with y hy
  rw [dist_eq_norm]
  refine (h (ha y) (ha z) (by positivity) fun x =>
    (dist_eq_norm' _ _).symm.trans_le (hy x).le).trans_lt ?_
  field_simp
  linarith

/-- Equal connections have equal terms. -/
theorem SliceTerm.limitTerm_congr (S : SliceTerm F) {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (hb : F.IsConnection b) (e : a = b) :
    S.limitTerm ha = S.limitTerm hb := by
  subst e
  rfl

/-- A continuous function of the times, also of the infinite ones, as a path. -/
def finiteTimes {Z : Type*} [NormedAddCommGroup Z] (c : C(EReal, Z)) : ℝ →ᵇ Z :=
  (BoundedContinuousFunction.mkOfCompact c).compContinuous
    ⟨Real.toEReal, continuous_coe_real_ereal⟩

/-- The terms along a path of connections, also at the infinite times. -/
def SliceTerm.pathTerm (S : SliceTerm F) {a : EReal → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsEndedPath a) : C(EReal, Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)) :=
  ⟨fun p => S.limitTerm (ha.isConnection p), S.continuous_limitTerm _ ha.tendstoUniformly⟩

end Terms

section Limits

variable {Z : Type*} [NormedAddCommGroup Z] (c : C(EReal, Z))

theorem tendsto_finiteTimes_atBot : Tendsto (finiteTimes c) atBot (𝓝 (c ⊥)) :=
  (c.continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot

theorem tendsto_finiteTimes_atTop : Tendsto (finiteTimes c) atTop (𝓝 (c ⊤)) :=
  (c.continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop

/-- Paths depend continuously on the function of the times. -/
theorem continuous_finiteTimes : Continuous (finiteTimes : C(EReal, Z) → ℝ →ᵇ Z) :=
  (BoundedContinuousFunction.continuous_compContinuous _).comp
    (ContinuousMap.isometryEquivBoundedOfCompact EReal Z).continuous

end Limits

end FurtherProofs.Orbifold
