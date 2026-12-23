/-
Real analytic maps of a connected real analytic manifold are determined by their germs.
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Topology.Connected.Clopen

/-!
# Rigidity of real analytic maps of a manifold

* `GX.eq_of_eventuallyEq_of_contMDiff`: two real analytic maps of a connected Hausdorff real
  analytic manifold without boundary into itself that agree near a point are equal.
* `GX.eq_of_forall_smul_eq_smul_of_contMDiff`: a group that acts faithfully on such a manifold by
  real analytic maps is rigid: two of its elements that act in the same way on a nonempty open
  set are equal.
-/

namespace GX

open Topology Set Filter

open scoped Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type*} [TopologicalSpace X]
  [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ω X] [PreconnectedSpace X] [T2Space X]

/-- Two real analytic maps of a connected Hausdorff real analytic manifold without boundary into
itself that agree near a point are equal: the set of the points near which they agree is open,
and it is closed because in charts the maps are analytic on a ball about the image of a limit
point. -/
theorem eq_of_eventuallyEq_of_contMDiff {f f' : X → X}
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω f) (hf' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω f') {x₀ : X}
    (h : f =ᶠ[𝓝 x₀] f') : f = f' := by
  have hA : IsOpen {x | f =ᶠ[𝓝 x] f'} := isOpen_setOfPred_eventually_nhds
  have hA' : IsClosed {x | f =ᶠ[𝓝 x] f'} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hfx : f x = f' x :=
      (isClosed_eq hf.continuous hf'.continuous).closure_subset_iff.2
        (fun y (hy : f =ᶠ[𝓝 y] f') => hy.self_of_nhds) hx
    have hW : IsOpen ((extChartAt 𝓘(ℝ, V) x).source ∩ f ⁻¹' (extChartAt 𝓘(ℝ, V) (f x)).source ∩
        f' ⁻¹' (extChartAt 𝓘(ℝ, V) (f x)).source) :=
      ((isOpen_extChartAt_source x).inter
        ((isOpen_extChartAt_source (f x)).preimage hf.continuous)).inter
        ((isOpen_extChartAt_source (f x)).preimage hf'.continuous)
    have hxW : x ∈ (extChartAt 𝓘(ℝ, V) x).source ∩ f ⁻¹' (extChartAt 𝓘(ℝ, V) (f x)).source ∩
        f' ⁻¹' (extChartAt 𝓘(ℝ, V) (f x)).source :=
      ⟨⟨mem_extChartAt_source x, mem_extChartAt_source (f x)⟩, by
        rw [mem_preimage, ← hfx]
        exact mem_extChartAt_source (f x)⟩
    set W := (extChartAt 𝓘(ℝ, V) x).source ∩ f ⁻¹' (extChartAt 𝓘(ℝ, V) (f x)).source ∩
        f' ⁻¹' (extChartAt 𝓘(ℝ, V) (f x)).source with hWdef
    have hO : IsOpen (extChartAt 𝓘(ℝ, V) x '' W) := by
      rw [(extChartAt 𝓘(ℝ, V) x).image_eq_target_inter_inv_preimage fun y hy => hy.1.1]
      exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hW
    have hF := (hO.analyticOn_iff_analyticOnNhd.1 ((contMDiffOn_iff_of_subset_source'
      (fun y hy => hy.1.1) fun y hy => hy.1.2).1 (hf.contMDiffOn (s := W))).analyticOn)
    have hF' := (hO.analyticOn_iff_analyticOnNhd.1 ((contMDiffOn_iff_of_subset_source'
      (fun y hy => hy.1.1) fun y hy => hy.2).1 (hf'.contMDiffOn (s := W))).analyticOn)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ (mem_image_of_mem _ hxW)
    have hN : extChartAt 𝓘(ℝ, V) x ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, V) x x) ε ∩ W ∈ 𝓝 x :=
      inter_mem ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
        (hW.mem_nhds hxW)
    obtain ⟨a, ⟨haB, haW⟩, ha⟩ := mem_closure_iff_nhds.1 hx _ hN
    have hcont : ContinuousAt (extChartAt 𝓘(ℝ, V) x).symm (extChartAt 𝓘(ℝ, V) x a) :=
      continuousAt_extChartAt_symm'' ((extChartAt 𝓘(ℝ, V) x).map_source haW.1.1)
    have ha' : f =ᶠ[𝓝 ((extChartAt 𝓘(ℝ, V) x).symm (extChartAt 𝓘(ℝ, V) x a))] f' := by
      rw [(extChartAt 𝓘(ℝ, V) x).left_inv haW.1.1]
      exact ha
    have heq := (hF.mono hball).eqOn_of_preconnected_of_eventuallyEq (hF'.mono hball)
      (convex_ball _ _).isPreconnected haB ((hcont.eventually ha').mono fun v hv => by
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, hv])
    refine mem_of_superset hN fun y hy => ?_
    have h1 := heq hy.1
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      (extChartAt 𝓘(ℝ, V) x).left_inv hy.2.1.1] at h1
    exact (extChartAt 𝓘(ℝ, V) (f x)).injOn hy.2.1.2 hy.2.2 h1
  have huniv := IsClopen.eq_univ ⟨hA', hA⟩ ⟨x₀, h⟩
  funext x
  have hx : x ∈ {x | f =ᶠ[𝓝 x] f'} := huniv ▸ mem_univ x
  exact hx.self_of_nhds

/-- A group that acts faithfully by real analytic maps on a connected Hausdorff real analytic
manifold without boundary is rigid: two of its elements that act in the same way on a nonempty
open set are equal. -/
theorem eq_of_forall_smul_eq_smul_of_contMDiff {G : Type*} [Group G] [MulAction G X]
    [FaithfulSMul G X] (hG : ∀ g : G, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ω fun x : X => g • x)
    (g h : G) (U : Set X) (hU : IsOpen U) (hU' : U.Nonempty) (hgh : ∀ x ∈ U, g • x = h • x) :
    g = h := by
  obtain ⟨x₀, hx₀⟩ := hU'
  have heq : (fun x : X => g • x) =ᶠ[𝓝 x₀] fun x : X => h • x :=
    mem_of_superset (hU.mem_nhds hx₀) hgh
  have := eq_of_eventuallyEq_of_contMDiff (hG g) (hG h) heq
  exact FaithfulSMul.eq_of_smul_eq_smul fun x => congrFun this x

end GX
