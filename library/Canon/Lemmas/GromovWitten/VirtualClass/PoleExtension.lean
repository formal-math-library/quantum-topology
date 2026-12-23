/-
Functions with poles as holomorphic maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# Functions with poles as maps to the sphere

A function that is holomorphic off finitely many poles becomes a holomorphic map to the sphere with
the value `∞` at the poles.

## Main definitions

* `GromovWitten.withPoles`: the map to the sphere.

## Main results

* `GromovWitten.mdifferentiable_withPoles`, `GromovWitten.order_withPoles`.
-/

open Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {X : Type*}

open scoped Classical in
/-- A function as a map to the sphere, with the value `∞` on the set `S`. -/
def withPoles (S : Set X) (f : X → ℂ) (x : X) : OnePoint ℂ :=
  if x ∈ S then ∞ else f x

theorem withPoles_of_mem {S : Set X} {f : X → ℂ} {x : X} (h : x ∈ S) : withPoles S f x = ∞ :=
  if_pos h

theorem withPoles_of_notMem {S : Set X} {f : X → ℂ} {x : X} (h : x ∉ S) : withPoles S f x = f x :=
  if_neg h

variable [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {S : Set X} {f : X → ℂ}

/-- Near a pole there are no others, and the function is not zero. -/
private theorem eventually_notMem_and_ne (hS : S.Finite) {p : X}
    (h : RiemannSurface.order f p < 0) : ∀ᶠ y in 𝓝[≠] p, y ∉ S ∧ f y ≠ 0 := by
  have hm : MeromorphicAt (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero h.ne
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((hS.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl.mem_nhds
        (show p ∉ S \ {p} from fun h => h.2 rfl)),
    mem_nhdsWithin_of_mem_nhds (chart_source_mem_nhds ℂ p),
    (tendsto_chartAt_punctured p).eventually
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero hm).1 h.ne_top)] with y hy hy' hs hf
  refine ⟨fun hyS => hy' ⟨hyS, hy⟩, ?_⟩
  rwa [Function.comp_apply, (chartAt ℂ p).left_inv hs] at hf

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
/-- The coordinate `1 / z` of the map near a pole. -/
private theorem chartInfty_withPoles {y : X} (hy : y ∉ S) (h : f y ≠ 0) :
    chartInfty (withPoles S f y) = (f y)⁻¹ := by
  rw [withPoles_of_notMem hy, chartInfty_apply, sphereInv_coe_of_ne h, chartZero_coe]

/-- **The order of the map at a pole.** -/
theorem order_withPoles (hS : S.Finite) {p : X} (h : RiemannSurface.order f p < 0) :
    RiemannSurface.order (fun y => chartInfty (withPoles S f y)) p = -RiemannSurface.order f p := by
  refine (meromorphicOrderAt_congr ?_).trans meromorphicOrderAt_inv
  filter_upwards [(tendsto_chartAt_symm_punctured p).eventually (eventually_notMem_and_ne hS h)]
    with w hw using chartInfty_withPoles hw.1 hw.2

/-- **A function with poles is a holomorphic map to the sphere.** -/
theorem mdifferentiable_withPoles (hS : S.Finite) (hf : ∀ x ∉ S, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hp : ∀ x ∈ S, RiemannSurface.order f x < 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (withPoles S f) := by
  intro p
  by_cases hpS : p ∈ S
  · set φ := chartAt ℂ p
    set h := fun y => chartInfty (withPoles S f y)
    have hh : ∀ y, h y = chartInfty (withPoles S f y) := fun _ => rfl
    have hpos : 0 < meromorphicOrderAt (h ∘ φ.symm) (φ p) := by
      have hneg := hp p hpS
      change 0 < RiemannSurface.order h p
      rw [order_withPoles hS hneg]
      generalize RiemannSurface.order f p = m at hneg
      cases m with
      | top => exact absurd hneg (by simp)
      | coe m =>
        have hm : m < 0 := by exact_mod_cast hneg
        exact_mod_cast neg_pos.2 hm
    have h0 : h p = 0 := by
      rw [hh, withPoles_of_mem hpS, chartInfty_apply, sphereInv_infty, chartZero_coe]
    have ha : AnalyticAt ℂ (h ∘ φ.symm) (φ p) := by
      refine (meromorphicAt_of_meromorphicOrderAt_ne_zero hpos.ne').analyticAt ?_
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, Function.comp_apply,
        φ.left_inv (mem_chart_source ℂ p), h0]
      exact tendsto_zero_of_meromorphicOrderAt_pos hpos
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h p := by
      refine ((mdifferentiableAt_iff_differentiableAt.2 ha.differentiableAt).comp p
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
          (mem_chart_source ℂ p))).congr_of_eventuallyEq ?_
      filter_upwards [chart_source_mem_nhds ℂ p] with y hy
      rw [Function.comp_apply, Function.comp_apply, φ.left_inv hy]
    refine MDifferentiableAt.congr_of_eventuallyEq (f := chartInfty.symm ∘ h)
      (MDifferentiableAt.comp p (mdifferentiableAt_atlas_symm chartInfty_mem_atlas
        (by rw [chartInfty_target]; trivial)) hd) ?_
    filter_upwards [eventually_nhdsWithin_iff.1 (eventually_notMem_and_ne hS (hp p hpS))] with y hy
    by_cases hyp : y = p
    · rw [hyp, Function.comp_apply, h0, withPoles_of_mem hpS, chartInfty_symm_apply, sphereInv_zero]
    · obtain ⟨hyS, hy0⟩ := hy hyp
      rw [Function.comp_apply, hh, chartInfty_withPoles hyS hy0, withPoles_of_notMem hyS,
        chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero hy0), inv_inv]
  · refine ((CFT.mdifferentiable_coe_onePoint (f p)).comp p (hf p hpS)).congr_of_eventuallyEq ?_
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hpS] with y hy
    exact withPoles_of_notMem hy

end GromovWitten
