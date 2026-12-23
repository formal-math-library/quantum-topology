/-
Integrals of closed one-forms along curves, on manifolds with boundary.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.LocalCohomology.Contraction
import Canon.Lemmas.Manifold.LocalCohomology.DiagonalNeighbourhood
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# Closed one-forms and their integrals along curves

Near each point a closed one-form is the differential of a function, and its integral along a curve
adds up the changes of such functions.  When the integrals along all loops vanish, these functions
fit together and the form is exact.

## Main results

* `FurtherTheorems.FibredClass.exists_isLocalPrimitive`: the Poincaré lemma, at boundary points too.
* `FurtherTheorems.FibredClass.continuous_speed`: the value on the velocity of a curve is continuous.
* `FurtherTheorems.FibredClass.exists_periods`: the integrals along loops, and primitives without them.
-/

open Set Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.FibredClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} {f g : M → ℝ} {x : M} {c : ℝ → M}

variable (I η) in
/-- Near the point `x` the function `f` is smooth with differential `η`. -/
def IsLocalPrimitive (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y ∧ ∀ v, mvfderiv I f y v = η y ![v]

/-- **The Poincaré lemma** for one-forms on a manifold with boundary. -/
theorem exists_isLocalPrimitive [IsManifold I ∞ M] (hs : Manifold.IsSmoothForm I η)
    (hd : Manifold.extDeriv I η = 0) (x : M) : ∃ f, IsLocalPrimitive I η f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  have key := Manifold.LocalCohomology.exists_primitive_of_convex Metric.isOpen_ball
    (convex_ball (extChartAt I x x) r) hball (p := extChartAt I x x) (η := η) (l := 0)
    ⟨Manifold.LocalCohomology.IsSmoothForm.mem_smoothFormsOn_unrestricted hs _,
      fun y _ => congrFun hd y⟩ ⟨Metric.mem_ball_self hr, mem_range_self _⟩
  generalize Manifold.LocalCohomology.chartForm I x _ = σ at key
  obtain ⟨f, rfl⟩ : ∃ f : M → ℝ, σ = fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y) :=
    ⟨fun y => σ y ![], funext fun y => ContinuousAlternatingMap.ext fun v =>
      congrArg (σ y) (Subsingleton.elim _ _)⟩
  refine ⟨f, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) x, (continuousAt_extChartAt (I := I)
    x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with y hy hy'
  obtain ⟨h, hdy⟩ := key y ⟨hy, hy'⟩
  rw [Manifold.formInChart_constOfIsEmpty] at h
  have hf : ContMDiffAt I 𝓘(ℝ) ∞ f y := contMDiffAt_iff_source.2 <|
    contMDiffWithinAt_iff_contDiffWithinAt.2 <| by
      simpa [Function.comp_def] using ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ
        (Fin 0)).symm.contDiff (n := ∞)).comp_contDiffWithinAt h
  exact ⟨hf, fun v => by
    rw [← hdy, Manifold.extDeriv_constOfIsEmpty_apply f y (hf.mdifferentiableAt (by simp))]; rfl⟩

/-- Two local primitives differ by a constant near the point. -/
theorem IsLocalPrimitive.eventually_sub_eq [IsManifold I ∞ M] (hf : IsLocalPrimitive I η f x)
    (hg : IsLocalPrimitive I η g x) : ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 (hf.and hg)
  refine Manifold.eventually_eq_of_mfderiv_eq_zero hUo (I := I) (s := fun y => f y - g y)
    (fun y hy => ?_) (fun y hy => ?_) hx
  all_goals
    have h1 := ((hU y hy).1.1.mdifferentiableAt (by simp)).hasMFDerivAt.sub
      ((hU y hy).2.1.mdifferentiableAt (by simp)).hasMFDerivAt
  · exact h1.mdifferentiableAt
  · exact h1.mfderiv.trans (sub_eq_zero.2 (ContinuousLinearMap.ext fun v =>
      ((hU y hy).1.2 v).trans ((hU y hy).2.2 v).symm))

/-- A function that differs from a local primitive by a constant is a local primitive. -/
theorem IsLocalPrimitive.congr_const_add {a : ℝ} (hf : IsLocalPrimitive I η f x)
    (h : ∀ᶠ y in 𝓝 x, g y = a + f y) : IsLocalPrimitive I η g x := by
  filter_upwards [hf, h.eventually_nhds] with y hy hg
  have h1 := (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ)) a y).add
    (hy.1.mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨(contMDiffAt_const.add hy.1).congr_of_eventuallyEq hg, fun v => ?_⟩
  refine Eq.trans ?_ (hy.2 v)
  exact (congrArg (fun L => L v) (h1.congr_of_eventuallyEq hg).mfderiv).trans (zero_add _)

variable (η) in
/-- The value of the form on the velocity of a curve. -/
def speed (c : ℝ → M) (t : ℝ) : ℝ := η (c t) ![mfderiv 𝓘(ℝ) I c t (1 : ℝ)]

/-- A local primitive changes along a curve at the speed of the curve. -/
theorem IsLocalPrimitive.hasDerivAt {t : ℝ} (hf : IsLocalPrimitive I η f (c t))
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) : HasDerivAt (f ∘ c) (speed η c t) t := by
  have h := (hf.self_of_nhds.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    ((hc t).mdifferentiableAt (by simp)).hasMFDerivAt
  have h' : HasFDerivAt (f ∘ c) (show ℝ →L[ℝ] ℝ from
      (mfderiv I 𝓘(ℝ) f (c t)).comp (mfderiv 𝓘(ℝ) I c t)) t := hasMFDerivAt_iff_hasFDerivAt.1 h
  exact h'.hasDerivAt.congr_deriv (hf.self_of_nhds.2 _)

/-- The speed of a smooth curve is continuous. -/
theorem continuous_speed (hη : ∀ x, ∃ f, IsLocalPrimitive I η f x) (hc : ContMDiff 𝓘(ℝ) I ∞ c) :
    Continuous (speed η c) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨f, hf⟩ := hη (c t)
  have h1 : ContDiffAt ℝ ∞ (f ∘ c) t := (hf.self_of_nhds.1.comp t (hc t)).contDiffAt
  have h2 : ContinuousAt (fun s => fderiv ℝ (f ∘ c) s 1) t :=
    (h1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  refine h2.congr ?_
  filter_upwards [(hc.continuous.continuousAt (x := t)).eventually hf.eventually_nhds] with s hs
  exact (IsLocalPrimitive.hasDerivAt hs hc).deriv

/-- The integral of the speed is the change of a local primitive. -/
theorem IsLocalPrimitive.eventually_integral_eq (hη : ∀ x, ∃ f, IsLocalPrimitive I η f x) {t : ℝ}
    (hf : IsLocalPrimitive I η f (c t)) (hc : ContMDiff 𝓘(ℝ) I ∞ c) :
    ∀ᶠ s in 𝓝 t, ∫ u in (0 : ℝ)..s, speed η c u =
      (∫ u in (0 : ℝ)..t, speed η c u) + (f (c s) - f (c t)) := by
  have hint := fun a b =>
    (continuous_speed hη hc).intervalIntegrable (μ := MeasureTheory.volume) a b
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.continuous.continuousAt (x := t)).eventually hf.eventually_nhds)
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ c) (a := t) (b := s)
    (fun u hu => IsLocalPrimitive.hasDerivAt (hball u
      ((convex_ball t r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hs hu)) hc) (hint t s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t s), h]
  rfl

/-- The differential of a smooth function is smooth and closed. -/
theorem isClosed_of_eq_mvfderiv [IsManifold I ∞ M] (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hη : ∀ x v, η x ![v] = mvfderiv I f x v) :
    Manifold.IsSmoothForm I η ∧ Manifold.extDeriv I η = 0 := by
  have hs := (Manifold.isSmoothForm_constOfIsEmpty_iff (I := I) f).2 hf
  obtain rfl : η = Manifold.extDeriv I fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y) := by
    refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl, hη]
    exact (Manifold.extDeriv_constOfIsEmpty_apply f x ((hf x).mdifferentiableAt (by simp)) _).symm
  exact ⟨hs.extDeriv, Manifold.extDeriv_extDeriv hs⟩

/-- The integral of the differential of a function along a loop is zero. -/
theorem integral_speed_eq_zero (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hη : ∀ x v, η x ![v] = mvfderiv I f x v) (hc : ContMDiff 𝓘(ℝ) I ∞ c) {γ : Path x x}
    (hγ : ∀ t : unitInterval, γ t = c t) : ∫ t in (0 : ℝ)..1, speed η c t = 0 := by
  have hp : ∀ y, IsLocalPrimitive I η f y := fun y =>
    Eventually.of_forall fun z => ⟨hf z, fun v => (hη z v).symm⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ c) (fun t _ => (hp _).hasDerivAt hc)
    ((continuous_speed (fun y => ⟨f, hp y⟩) hc).intervalIntegrable 0 1)]
  have h0 : x = c 0 := γ.source.symm.trans (hγ 0)
  have h1 : x = c 1 := γ.target.symm.trans (hγ 1)
  rw [Function.comp_apply, Function.comp_apply, ← h0, ← h1, sub_self]

/-- The integrals of a closed one-form along loops are the values of a homomorphism, and the form is
exact when this is trivial. -/
theorem exists_periods [IsManifold I ∞ M] (hη : ∀ x, ∃ f, IsLocalPrimitive I η f x) (x₀ : M) :
    ∃ v : Additive (FundamentalGroup M x₀) →+ ℝ,
      (∀ (c : ℝ → M) (γ : Path x₀ x₀), ContMDiff 𝓘(ℝ) I ∞ c → (∀ t : unitInterval, γ t = c t) →
        ∫ t in (0 : ℝ)..1, speed η c t =
          v (.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) ∧
      ∀ [PathConnectedSpace M] [LocallyPathConnectedSpace M], v = 0 →
        ∃ f : M → ℝ, ∀ x, IsLocalPrimitive I η f x := by
  choose f hf using hη
  let φ : M → M → Multiplicative ℝ := fun x y => .ofAdd (f x y - f x x)
  have hφ : IsLocalCocycle φ := by
    refine ⟨fun x => by simp [φ], fun x => ?_⟩
    filter_upwards [(hf x).eventually_nhds] with y hy
    filter_upwards [IsLocalPrimitive.eventually_sub_eq hy (hf y)] with z hz
    show Multiplicative.ofAdd (f x z - f x x) = .ofAdd (f x y - f x x) * .ofAdd (f y z - f y y)
    rw [← ofAdd_add]
    exact congrArg _ (by linarith)
  refine ⟨MonoidHom.toAdditiveLeft (hφ.holonomy x₀)⁻¹, fun c γ hc hγ => ?_, fun h => ?_⟩
  · have h := hφ.holonomy_eq γ (fun t => .ofAdd (∫ u in (0 : ℝ)..t, speed η c u)) fun t => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        ((hf (c t)).eventually_integral_eq (fun x => ⟨f x, hf x⟩) hc)] with s hs
      rw [hs, hγ, hγ]
      rfl
    have h1 := congrArg (fun a : Multiplicative ℝ => a⁻¹.toAdd) h
    refine Eq.symm (h1.trans ?_)
    simp
  · have hol : hφ.holonomy x₀ = 1 := inv_eq_one.1 (MonoidHom.toAdditiveLeft.injective h)
    obtain ⟨g, hg⟩ := hφ.exists_potential x₀ hol
    refine ⟨fun x => (g x).toAdd, fun x => (hf x).congr_const_add (a := (g x).toAdd - f x x) ?_⟩
    filter_upwards [hg x] with y hy
    simp only [hy, φ, toAdd_mul, toAdd_ofAdd]
    ring

end FurtherTheorems.FibredClass
