/-
Operators of the form `d/dt - A + B(t)` on sections of class `L²_1` over a cylinder.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.JetPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.SpectralFlow.RegularScale.RegularSolutions

/-!
# Evolution operators on a cylinder

Let `A` be a symmetric operator of first order on the sections over a closed manifold, and let
`B(t)` be bounded operators.  The operator `d/dt - A + B(t)` acts on the sections of class `L²_1`
over the cylinder.  The path of a section solves the equation against test vectors if the section
solves it.

## Main definitions

* `FurtherProofs.Orbifold.IsTimeOperator A L`: the operator `L` is `d/dt - A`.
* `FurtherProofs.Orbifold.MetricBundle.sliceTerm F B`: the operator `B(t)`.

## Main results

* `FurtherProofs.Orbifold.IsTimeOperator.isWeak`: sections of class `L²_1` which solve the
  equation are paths which solve it against test vectors.
* `FurtherProofs.Orbifold.IsTimeOperator.exists_jet_of_isWeak`: conversely, square integrable
  paths which solve the equation against test vectors are sections of class `L²_1`.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed.Cylinder (IsWeak toCompletion toCompletion_apply)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Weak

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {A : Module.End ℝ S}
  {B : ℝ → Completion S →L[ℝ] Completion S} {f x : ℝ → Completion S} {v v' : ℝ → S}

/-- The product of a weak solution with a path of vectors. -/
private theorem hasDerivAt_inner (hx : IsWeak toCompletion (-(toCompletion ∘ₗ A)) B f x) {t : ℝ}
    (hc : ContinuousAt x t) (hv : HasDerivAt v (v' t) t) :
    HasDerivAt (fun s => ⟪x s, (v s : Completion S)⟫)
      (⟪x t, ((v' t + A (v t) : S) : Completion S)⟫ +
        ⟪f t - B t (x t), (v t : Completion S)⟫) t := by
  have h1 := hx (v t) t
  have h2 : HasDerivAt (fun s => ⟪x s, (v s : Completion S) - v t⟫)
      ⟪x t, (v' t : Completion S)⟫ t := by
    have h3 : HasDerivAt (fun s => (v s : Completion S)) (v' t) t :=
      (Completion.toComplL (𝕜 := ℝ) (E := S)).hasFDerivAt.comp_hasDerivAt t hv
    rw [hasDerivAt_iff_tendsto_slope] at h3 ⊢
    refine ((hc.tendsto.mono_left nhdsWithin_le_nhds).inner (𝕜 := ℝ) h3).congr fun s => ?_
    simp [slope_def_module, inner_smul_right]
  refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp only [toCompletion_apply, LinearMap.neg_apply, LinearMap.comp_apply, Completion.coe_add,
      inner_add_right, inner_sub_left, inner_neg_right]
    ring
  · simp [inner_sub_right]

private theorem integrable_inner (hx : Continuous x) (hv : Continuous v)
    (hc : HasCompactSupport v) : Integrable fun t => ⟪x t, (v t : Completion S)⟫ :=
  (hx.inner ((Completion.continuous_coe S).comp hv)).integrable_of_hasCompactSupport <|
    hc.mono <| Function.support_subset_iff'.2 fun t ht => by
      rw [Function.notMem_support.1 ht, Completion.coe_zero, inner_zero_right]

/-- The equation of a weak solution against a path with compact support. -/
private theorem integral_inner_eq (hx : IsWeak toCompletion (-(toCompletion ∘ₗ A)) B f x)
    (hc : Continuous x) (hf : Continuous fun t => f t - B t (x t))
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous fun t => v' t + A (v t))
    (hs : HasCompactSupport v) : ∫ t, ⟪x t, ((v' t + A (v t) : S) : Completion S)⟫ =
      -∫ t, ⟪f t - B t (x t), (v t : Completion S)⟫ := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun t => (hv t).continuousAt
  have hs' : HasCompactSupport fun t => v' t + A (v t) :=
    ((funext fun t => (hv t).deriv : deriv v = v') ▸ hs.deriv).add (hs.comp_left (map_zero A))
  have h1 := integrable_inner hc hv' hs'
  have h2 := integrable_inner hf hvc hs
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← integral_add h1 h2]
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => hasDerivAt_inner hx hc.continuousAt (hv t)) (h1.add h2) (integrable_inner hc hvc hs)

end Weak

/-- Sums of bounded operators on a completion are continuous. -/
local instance continuousAdd_completion {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] : @ContinuousAdd (Completion S →L[ℝ] Completion S)
      ContinuousLinearMap.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      ContinuousLinearMap.addCommMonoid.toAddMonoid.toAddZeroClass.toAddZero.toAdd :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {u : ℝ × N → V}

variable (F) in
/-- The operators `B(t)` on the square integrable sections over the cylinder. -/
def MetricBundle.sliceTerm :
    (ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) →L[ℝ]
      Lp V 2 T.cylinder.volume →L[ℝ] Lp V 2 T.cylinder.volume :=
  (F.sliceEquiv.symm.toContinuousLinearEquiv.arrowCongr
    F.sliceEquiv.symm.toContinuousLinearEquiv : _ →L[ℝ] _) ∘L FloerAnalysis.fibreMul volume 2

/-- The values of the operators. -/
theorem MetricBundle.coeFn_sliceEquiv_sliceTerm
    (B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv (F.sliceTerm B f) =ᵐ[volume] fun t => B t (F.sliceEquiv f t) := by
  have h : F.sliceEquiv (F.sliceTerm B f) = FloerAnalysis.fibreMul volume 2 B (F.sliceEquiv f) :=
    F.sliceEquiv.apply_symm_apply _
  rw [h]
  exact FloerAnalysis.coeFn_fibreMul B _

/-- The inner product of a square integrable section with a smooth one. -/
private theorem integral_inner_path (hu : F.cylinder.IsSmooth u) (hc : HasCompactSupport u)
    {f : Lp V 2 T.cylinder.volume} {x : ℝ → Completion (SmoothSection F)}
    (hf : F.sliceEquiv f =ᵐ[volume] x) : ∫ p, ⟪f p, u p⟫ ∂T.cylinder.volume =
      ∫ t, ⟪x t, (hu.path t : Completion (SmoothSection F))⟫ := by
  have h1 : MemLp u 2 T.cylinder.volume := hu.memLp 2 hc
  have h2 := F.sliceEquiv.inner_map_map f h1.toLp
  rw [L2.inner_def, L2.inner_def] at h2
  refine (integral_congr_ae ?_).trans (h2.symm.trans (integral_congr_ae ?_))
  · filter_upwards [h1.coeFn_toLp] with p hp
    rw [hp]
  · filter_upwards [hf, hu.coeFn_sliceEquiv h1.coeFn_toLp] with t h3 h4
    rw [h3, h4]

/-- The operator `L` on the sections of class `L²_1` over the cylinder is `d/dt - A`, and its weak
solutions are solutions. -/
structure IsTimeOperator (A : Module.End ℝ (SmoothSection F))
    (L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume) : Prop where
  isSmooth {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) :
    F.cylinder.IsSmooth fun p => A (hu.path p.1) p.2
  ae_eq {J : F.cylinder.jets} {u : ℝ × N → V} (hJ : F.cylinder.IsJet J.1 u) :
    L J =ᵐ[T.cylinder.volume] fun p => F.cylinder.deriv 0 u p - A (hJ.isSmooth.path p.1) p.2
  exists_jet {f g : Lp V 2 T.cylinder.volume}
    (h : ∀ (u : ℝ × N → V) (hu : F.cylinder.IsSmooth u), HasCompactSupport u →
      ∫ p, ⟪f p, F.cylinder.deriv 0 u p + A (hu.path p.1) p.2⟫ ∂T.cylinder.volume =
        -∫ p, ⟪g p, u p⟫ ∂T.cylinder.volume) :
    ∃ J : F.cylinder.jets, F.cylinder.jetValue J = f ∧ L J = g

/-- The integrated equation is a closed condition. -/
private theorem isClosed_integrated {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {p : X → ℝ →ᵇ G} (hp : Continuous p)
    {f : X → Lp G 2 (volume : Measure ℝ)} (hf : Continuous f) (a b : ℝ) (v w : G) :
    IsClosed {x | ⟪p x b, v⟫ - ⟪p x a, v⟫ =
      (∫ t in a..b, ⟪f x t, v⟫) + ∫ t in a..b, ⟪p x t, w⟫} := by
  have h1 (s : Set ℝ) (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
      Continuous fun x => ∫ t in s, ⟪f x t, v⟫ := by
    refine (hf.inner (continuous_const (y := indicatorConstLp 2 hs hs' v))).congr fun x => ?_
    rw [real_inner_comm, L2.inner_indicatorConstLp_eq_setIntegral_inner]
    simp only [real_inner_comm]
  have h2 : Continuous fun x => ∫ t in a..b, ⟪f x t, v⟫ :=
    (h1 _ measurableSet_Ioc measure_Ioc_lt_top.ne).sub
      (h1 _ measurableSet_Ioc measure_Ioc_lt_top.ne)
  have h3 : Continuous fun x => ∫ t in a..b, ⟪p x t, w⟫ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      exact ((hp.comp continuous_fst).eval continuous_snd).inner continuous_const) _ _
  exact isClosed_eq (((hp.eval_const b).inner continuous_const).sub
    ((hp.eval_const a).inner continuous_const)) (h2.add h3)

namespace IsTimeOperator

variable {A : Module.End ℝ (SmoothSection F)} {L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
  (h : IsTimeOperator A L)
include h

omit [T2Space N] in
/-- The integrated equation for a smooth section. -/
private theorem integral_path (hA : A.IsSymmetric) (hu : F.cylinder.IsSmooth u)
    (φ : SmoothSection F) (a b : ℝ) : ⟪hu.path b, φ⟫ - ⟪hu.path a, φ⟫ =
      (∫ t in a..b, ⟪(hu.cylinder_deriv_zero.sub (h.isSmooth hu)).path t, φ⟫) +
        ∫ t in a..b, ⟪hu.path t, A φ⟫ := by
  have hd := hu.cylinder_deriv_zero
  rw [← intervalIntegral.integral_add
    (((hd.sub (h.isSmooth hu)).continuous_path.inner continuous_const).intervalIntegrable _ _)
    ((hu.continuous_path.inner continuous_const).intervalIntegrable _ _)]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ⟪hu.path t, φ⟫)
    (fun t _ => ?_) ?_).symm
  · refine ((hu.hasDerivAt_path t).inner ℝ (hasDerivAt_const t φ)).congr_deriv ?_
    have h1 : (hd.sub (h.isSmooth hu)).path t = hd.path t - A (hu.path t) := rfl
    rw [h1, inner_zero_right, zero_add, inner_sub_left, hA _ φ, sub_add_cancel]
  · exact (((hd.sub (h.isSmooth hu)).continuous_path.inner continuous_const).add
      (hu.continuous_path.inner continuous_const)).intervalIntegrable _ _

/-- The integrated equation. -/
theorem inner_sub_inner (hA : A.IsSymmetric) (J : F.cylinder.jets) (φ : SmoothSection F) (a b : ℝ) :
    ⟪F.slicePath J b, toCompletion φ⟫ - ⟪F.slicePath J a, toCompletion φ⟫ =
      (∫ t in a..b, ⟪F.sliceEquiv (L J) t, toCompletion φ⟫) +
        ∫ t in a..b, ⟪F.slicePath J t, toCompletion (A φ)⟫ := by
  refine MetricBundle.jets_induction (isClosed_integrated F.slicePath.continuous
    (F.sliceEquiv.continuous.comp L.continuous) a b _ _) (fun J w _ hJ => ?_) J
  have hw := hJ.isSmooth
  have h1 := h.integral_path hA hw φ a b
  have h2 : ∫ t in a..b, ⟪F.sliceEquiv (L J) t, toCompletion φ⟫ =
      ∫ t in a..b, ⟪(hw.cylinder_deriv_zero.sub (h.isSmooth hw)).path t, φ⟫ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hw.cylinder_deriv_zero.sub (h.isSmooth hw)).coeFn_sliceEquiv (h.ae_eq hJ)]
      with t ht _
    rw [ht]
    exact Completion.inner_coe _ _
  have h3 (t : ℝ) (v : SmoothSection F) : ⟪F.slicePath J t, toCompletion v⟫ = ⟪hw.path t, v⟫ := by
    rw [hJ.slicePath_apply]
    exact Completion.inner_coe _ _
  simp only [h3, Function.comp_apply, h2]
  exact h1

/-- **The path of a solution** solves the equation against test vectors. -/
theorem isWeak (hA : A.IsSymmetric)
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {J : F.cylinder.jets} {f : ℝ → Completion (SmoothSection F)} (hf : Continuous f)
    (hJ : F.sliceEquiv (L J + F.sliceTerm B (F.cylinder.jetValue J)) =ᵐ[volume] f) :
    IsWeak toCompletion (-(toCompletion ∘ₗ A)) B f (F.slicePath J) := by
  intro φ t
  set p := F.slicePath J
  have hp : Continuous fun t => B t (p t) := B.continuous.clm_apply p.continuous
  have h1 : F.sliceEquiv (L J) =ᵐ[volume] fun t => f t - B t (p t) := by
    have h2 := Lp.coeFn_add (F.sliceEquiv (L J))
      (F.sliceEquiv (F.sliceTerm B (F.cylinder.jetValue J)))
    filter_upwards [hJ, h2, MetricBundle.coeFn_sliceEquiv_sliceTerm B (F.cylinder.jetValue J),
      MetricBundle.coeFn_sliceEquiv_jetValue J] with t h3 h4 h5 h6
    rw [map_add, h4, Pi.add_apply, h5, h6] at h3
    exact eq_sub_of_add_eq h3
  have h2 : Continuous fun t => ⟪f t - B t (p t), toCompletion φ⟫ :=
    (hf.sub hp).inner continuous_const
  have h3 : Continuous fun t => ⟪p t, toCompletion (A φ)⟫ := p.continuous.inner continuous_const
  have h4 (s : ℝ) : ⟪p s, toCompletion φ⟫ = ⟪p 0, toCompletion φ⟫ +
      ∫ t in 0..s, (⟪f t - B t (p t), toCompletion φ⟫ + ⟪p t, toCompletion (A φ)⟫) := by
    rw [intervalIntegral.integral_add (h2.intervalIntegrable _ _) (h3.intervalIntegrable _ _),
      ← sub_eq_iff_eq_add', h.inner_sub_inner hA]
    refine congrArg (· + _) (intervalIntegral.integral_congr_ae ?_)
    filter_upwards [h1] with t ht _
    rw [ht]
  have h5 := ((h2.add h3).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add ⟪p 0, toCompletion φ⟫
  refine (h5.congr_of_eventuallyEq (.of_forall h4)).congr_deriv ?_
  rw [Pi.add_apply, inner_sub_left, LinearMap.neg_apply, inner_neg_right, LinearMap.comp_apply]
  ring

/-- **Square integrable solutions** of the equation against test vectors are sections of class
`L²_1`. -/
theorem exists_jet_of_isWeak
    {B : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {f x : ℝ → Completion (SmoothSection F)} (hf : Continuous f) (hf' : MemLp f 2 volume)
    (hx : Continuous x) (hx' : MemLp x 2 volume)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ A)) B f x) :
    ∃ J : F.cylinder.jets, ⇑(F.slicePath J) = x ∧
      F.sliceEquiv (L J + F.sliceTerm B (F.cylinder.jetValue J)) =ᵐ[volume] f := by
  have hBx : Continuous fun t => B t (x t) := B.continuous.clm_apply hx
  have hr : MemLp (fun t => f t - B t (x t)) 2 volume := hf'.sub
    (hx'.of_le_mul (c := ‖B‖) hBx.aestronglyMeasurable (.of_forall fun t =>
      (B t).le_of_opNorm_le (B.norm_coe_le_norm t) _))
  obtain ⟨J, hJ, hLJ⟩ := h.exists_jet (f := F.sliceEquiv.symm hx'.toLp)
    (g := F.sliceEquiv.symm hr.toLp) fun u hu hc => by
      have hd := hu.cylinder_deriv_zero
      have hs : HasCompactSupport fun p => F.cylinder.deriv 0 u p + A (hu.path p.1) p.2 :=
        hu.hasCompactSupport_deriv_add hc A
      have h1 := integral_inner_path (hd.add (h.isSmooth hu)) hs (x := x)
        ((F.sliceEquiv.apply_symm_apply hx'.toLp).symm ▸ hx'.coeFn_toLp)
      have h2 := integral_inner_path hu hc (x := fun t => f t - B t (x t))
        ((F.sliceEquiv.apply_symm_apply hr.toLp).symm ▸ hr.coeFn_toLp)
      exact h1.trans ((integral_inner_eq hw hx (hf.sub hBx) hu.hasDerivAt_path
        (hd.add (h.isSmooth hu)).continuous_path (hu.hasCompactSupport_path hc)).trans
          (congrArg Neg.neg h2).symm)
  refine ⟨J, ?_, ?_⟩
  · refine (F.slicePath J).continuous.ae_eq_iff_eq volume hx |>.1
      ((MetricBundle.coeFn_sliceEquiv_jetValue J).symm.trans ?_)
    rw [hJ, F.sliceEquiv.apply_symm_apply]
    exact hx'.coeFn_toLp
  · rw [hJ, map_add, hLJ, F.sliceEquiv.apply_symm_apply]
    have h1 := MetricBundle.coeFn_sliceEquiv_sliceTerm B (F.sliceEquiv.symm hx'.toLp)
    rw [F.sliceEquiv.apply_symm_apply] at h1
    have h2 := Lp.coeFn_add hr.toLp (F.sliceEquiv (F.sliceTerm B (F.sliceEquiv.symm hx'.toLp)))
    filter_upwards [h2, hr.coeFn_toLp, h1, hx'.coeFn_toLp] with t h2 h3 h4 h5
    rw [h2, Pi.add_apply, h3, h4, h5, sub_add_cancel]

end IsTimeOperator

end FurtherProofs.Orbifold
