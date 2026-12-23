/-
Closed one-forms on a manifold whose flat bundles are trivial, and on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ParacompactSection
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.Manifold.DifferentialForm.ChartBallPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.ModelTopology

/-!
# Closed one-forms

A closed one-form on a manifold has local primitives, unique up to constants.  So when the flat
bundles over the manifold are trivial, every closed one-form is the differential of a function.

## Main results

* `FurtherTheory.Faithful.IsFlatAcyclic.exists_primitive`: closed one-forms are exact.
* `FurtherTheory.Faithful.exists_primitive_irreducibleModuli`: closed one-forms on the moduli space.
-/

open Filter Topology Set Metric Manifold QuantumRep.SUn
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.Faithful

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A function whose differential vanishes near a point is constant near the point. -/
theorem eventually_eq_of_hasMFDerivAt_zero {f : M → ℝ} {x : M}
    (h : ∀ᶠ y in 𝓝 x, HasMFDerivAt I 𝓘(ℝ) f y 0) : ∀ᶠ y in 𝓝 x, f y = f x := by
  set e := extChartAt I x with he
  have hS : ∀ᶠ u in 𝓝 (e x), u ∈ e.target ∧ HasMFDerivAt I 𝓘(ℝ) f (e.symm u) 0 := by
    have h1 := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv] at h1
    exact Eventually.and (extChartAt_target_mem_nhds x) (h1.eventually h)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hS
  have hd : ∀ u ∈ ball (e x) r, HasFDerivAt (f ∘ e.symm) (0 : E →L[ℝ] ℝ) u := fun u hu => by
    have h1 := mdifferentiableWithinAt_extChartAt_symm (I := I) (hball u hu).1
    rw [I.range_eq_univ, mdifferentiableWithinAt_univ] at h1
    have h2 := ((hball u hu).2.comp u h1.hasMFDerivAt).hasFDerivAt
    rwa [ContinuousLinearMap.zero_comp] at h2
  filter_upwards [(continuousAt_extChartAt (I := I) x).preimage_mem_nhds (ball_mem_nhds _ hr),
    extChartAt_source_mem_nhds (I := I) x] with y hy hy'
  have h3 := (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := f ∘ e.symm)
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (fderivWithin_of_isOpen isOpen_ball hu).trans (hd u hu).fderiv) hy
    (mem_ball_self hr)
  rwa [Function.comp_apply, Function.comp_apply, e.left_inv hy', extChartAt_to_inv] at h3

variable [FiniteDimensional ℝ E]

/-- A closed one-form has a primitive near every point. -/
theorem exists_local_primitive {γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : IsSmoothForm I γ) (hγ' : Manifold.extDeriv I γ = 0) (x₀ : M) :
    ∃ (O : Set M) (f : M → ℝ), IsOpen O ∧ x₀ ∈ O ∧ ∀ x ∈ O, ContMDiffAt I 𝓘(ℝ) ∞ f x ∧
      ∀ w, mfderiv I 𝓘(ℝ) f x w = γ x ![w] := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := I) x₀)
  obtain ⟨θ, hθ, hθγ⟩ := Gauge.exists_real_primitive_on_chartBall hball (σ := γ)
    (fun x _ => (hγ x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)) fun x _ => by rw [hγ']; rfl
  refine ⟨(extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball (extChartAt I x₀ x₀) r,
    fun x => θ x ![], ?_, ⟨mem_extChartAt_source x₀, mem_ball_self hr⟩, fun x hx => ?_⟩
  · exact (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀)
      isOpen_ball
  · have h1 := hθ x hx
    have h2 := hθγ x hx
    rw [eq_constOfIsEmpty θ] at h1 h2
    rw [formInChart_constOfIsEmpty] at h1
    have h3 : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => θ x ![]) x := by
      refine contMDiffAt_iff_source.2 (ContDiffWithinAt.contMDiffWithinAt ?_)
      exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.contDiff.contDiffAt
        |>.comp_contDiffWithinAt _ h1
    refine ⟨h3, fun w => ?_⟩
    rw [← extDeriv_constOfIsEmpty_apply _ x (h3.mdifferentiableAt (by simp)), h2]

/-- **Closed one-forms on a manifold whose flat bundles are trivial are exact.** -/
theorem IsFlatAcyclic.exists_primitive [T2Space M] [ParacompactSpace M]
    (hM : IsFlatAcyclic (Multiplicative ℝ) (univ : Set M))
    {γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : IsSmoothForm I γ) (hγ' : Manifold.extDeriv I γ = 0) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w] := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  choose O φ hO hxO hφ hφγ using exists_local_primitive hγ hγ'
  have hD (x q : M) (hq : q ∈ O x) : ∃ L : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ) (φ x) q L ∧
      ∀ w : E, L w = γ q ![w] :=
    ⟨_, ((hφ x q hq).mdifferentiableAt (by simp)).hasMFDerivAt, hφγ x q hq⟩
  obtain ⟨b, hb⟩ := exists_flatSection_of_paracompactSpace hM
    (β := fun x q => Multiplicative.ofAdd (φ x q)) hO hxO fun x y p hp => by
      have h1 : ∀ᶠ q in 𝓝 p, HasMFDerivAt I 𝓘(ℝ) (fun q => φ x q - φ y q) q 0 := by
        filter_upwards [((hO x).inter (hO y)).mem_nhds hp] with q hq
        obtain ⟨L, hL, hLγ⟩ := hD x q hq.1
        obtain ⟨L', hL', hLγ'⟩ := hD y q hq.2
        obtain rfl : L = L' := ContinuousLinearMap.ext fun w => (hLγ w).trans (hLγ' w).symm
        exact (hL.sub hL').congr_mfderiv (sub_self L)
      filter_upwards [eventually_eq_of_hasMFDerivAt_zero h1] with q hq
      exact congrArg Multiplicative.ofAdd hq
  have key (x : M) : (fun q => (b q).toAdd) =ᶠ[𝓝 x] fun q => φ x q + ((b x).toAdd - φ x x) := by
    filter_upwards [hb x x (hxO x)] with q hq
    have h1 : (b q).toAdd - φ x q = (b x).toAdd - φ x x := congrArg Multiplicative.toAdd hq
    linarith
  refine ⟨fun q => (b q).toAdd, fun x => ?_, fun x w => ?_⟩
  · exact ((hφ x x (hxO x)).add contMDiffAt_const).congr_of_eventuallyEq (key x)
  · obtain ⟨L, hL, hLγ⟩ := hD x x (hxO x)
    have h1 := ((hL.add (hasMFDerivAt_const ((b x).toAdd - φ x x) x)).congr_of_eventuallyEq
      (key x)).congr_mfderiv (add_zero L)
    exact (congrArg (fun L : E →L[ℝ] ℝ => L w) h1.mfderiv).trans (hLγ w)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **Closed one-forms on the moduli space are exact**, where every representation is irreducible,
for every smooth structure. -/
theorem exists_primitive_irreducibleModuli {g n : ℕ} {d : ZMod n} (hg : 2 ≤ g) (hn : 0 < n)
    (h : irreducibleModuli g n d = univ) [ChartedSpace H (irreducibleModuli g n d)]
    [IsManifold I ∞ (irreducibleModuli g n d)]
    {γ : (x : irreducibleModuli g n d) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hγ : IsSmoothForm I γ) (hγ' : Manifold.extDeriv I γ = 0) :
    ∃ f : irreducibleModuli g n d → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w] := by
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) := isCompact_iff_compactSpace.1 (h ▸ isCompact_univ)
  exact (isFlatAcyclic_irreducibleModuli hg hn h).exists_primitive hγ hγ'

end FurtherTheory.Faithful
