/-
A stable map is unramified where it has no branch points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchCount
import Canon.Lemmas.GromovWitten.VirtualClass.GluedStable
import Canon.Lemmas.StableMappingClass.Moduli.Charts.LocalInjective

/-!
# Unramified stable maps

Over a point that is no branch point a stable map has no branches of nodes and is injective near
every point.

## Main results

* `GromovWitten.exists_injOn_of_mapRamification_eq_zero`
* `GromovWitten.FixedMaps.exists_injOn_of_notMem_branchPoints`
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A map that is not constant near a point and not ramified there is injective near it. -/
theorem exists_injOn_of_mapRamification_eq_zero {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    {f : X → Y} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : X} (h : mapRamification f x = 0)
    (hne : ¬ ∀ᶠ y in 𝓝 x, f y = f x) : ∃ U ∈ 𝓝 x, InjOn f U := by
  set c := chartAt ℂ (f x)
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ c.source :=
    (hf x).continuousAt.eventually (c.open_source.mem_nhds (mem_chart_source ℂ (f x)))
  have hd : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => c (f y)) y := by
    filter_upwards [hs] with y hy
    exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hy).comp y (hf y)
  have ha := analyticAt_chart (mem_chart_source ℂ x) hd
  set F := (fun y => c (f y)) ∘ (chartAt ℂ x).symm with hF
  have h0 : analyticOrderAt (fun w => F w - F (chartAt ℂ x x)) (chartAt ℂ x x) ≠ 0 :=
    analyticOrderAt_ne_zero.2 ⟨ha.sub analyticAt_const, sub_self _⟩
  have h1 : RiemannSurface.order (fun y => c (f y) - c (f x)) x = ((1 : ℤ) : WithTop ℤ) := by
    rw [mapRamification, ramification, order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha] at h
    rw [order_sub_eq_analyticOrderAt (mem_chart_source ℂ x) ha]
    rw [← hF] at h ⊢
    generalize hk : analyticOrderAt (fun w => F w - F (chartAt ℂ x x)) (chartAt ℂ x x) = k
      at h h0 ⊢
    cases k with
    | top =>
      refine absurd ?_ hne
      have h2 := analyticOrderAt_eq_top.1 hk
      have h3 := (chartAt ℂ x).continuousAt (mem_chart_source ℂ x)
      filter_upwards [h3.eventually h2, hs, (chartAt ℂ x).open_source.mem_nhds
        (mem_chart_source ℂ x)] with y hy hy1 hy2
      rw [hF, comp_apply, comp_apply, (chartAt ℂ x).left_inv hy2,
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x), sub_eq_zero] at hy
      exact c.injOn hy1 (mem_chart_source ℂ (f x)) hy
    | coe k =>
      simp only [ENat.map_natCast] at h ⊢
      have hk : k ≠ 0 := fun h' => h0 (by simp [h'])
      have h2 : ((k : ℤ) - 1).toNat = 0 := h
      exact_mod_cast (by omega : k = 1)
  obtain ⟨U, hU, hUf⟩ := exists_nhds_injOn_of_order_sub_eq_one hd h1
  exact ⟨U, hU, fun a ha b hb hab => hUf ha hb (congrArg c hab)⟩

/-- Natural numbers that add up to zero over a set are all zero. -/
theorem eq_zero_of_finsum_mem_eq_zero {ι : Type*} {s : Set ι} {m : ι → ℕ}
    (hs : (s ∩ support m).Finite) (h : ∑ᶠ i ∈ s, m i = 0) {i : ι} (hi : i ∈ s) : m i = 0 := by
  classical
  rw [finsum_mem_eq_sum_of_inter_support_eq m (t := hs.toFinset) (by simp [inter_assoc]),
    Finset.sum_eq_zero_iff] at h
  exact by_contra fun h0 => h0 (h i (hs.mem_toFinset.2 ⟨hi, h0⟩))

namespace FixedMaps

open scoped Classical in
/-- **Where a map has no branch points**, it has no nodes and is injective near every point, if the
components on which it is constant are stable. -/
theorem exists_injOn_of_notMem_branchPoints {n : ℕ} {C : NodalCurve n} {f : C.carrier → OnePoint ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {x : C.carrier}
    (hs : (∀ y ∈ connectedComponent x, f y = f x) → 2 <
      2 * Surface.genus (connectedComponent x) + (C.branchSet ∩ connectedComponent x).ncard)
    (hx : f x ∉ branchPoints C f) : x ∉ C.branchSet ∧ ∃ U ∈ 𝓝 x, InjOn f U := by
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have h := Multiset.count_eq_zero_of_notMem hx
  rw [count_branchPoints hf, Nat.add_eq_zero_iff] at h
  by_cases hc : ∀ y ∈ connectedComponent x, f y = f x
  · have h1 := eq_zero_of_finsum_mem_eq_zero ?_ h.1 (mem_image_of_mem _ hc)
    · have h2 := hs hc
      omega
    · refine (finite_range (ι := ConnectedComponents C.carrier)
        (Quotient.lift connectedComponent fun _ _ h => h)).subset ?_
      rintro _ ⟨⟨y, -, rfl⟩, -⟩
      exact ⟨ConnectedComponents.mk y, rfl⟩
  · have h1 := eq_zero_of_finsum_mem_eq_zero ?_ h.2 (i := x) ⟨rfl, hc⟩
    · rw [Nat.add_eq_zero_iff] at h1
      refine ⟨fun h' => ?_, exists_injOn_of_mapRamification_eq_zero hf h1.1 ?_⟩
      · rw [if_pos h'] at h1
        exact one_ne_zero h1.2
      · rwa [← forall_mem_connectedComponent_iff hf]
    · refine ((finite_mapRamification hf).union (finite_range C.branch)).subset fun y hy => ?_
      by_contra h
      simp only [mem_union, mem_ofPred, not_or, not_not] at h
      refine hy.2 ?_
      simp only
      rw [h.1, if_neg (show y ∉ C.branchSet from h.2), add_zero]

/-- **Where a stable map has no branch points**, it has no nodes and is injective near every
point. -/
theorem StableMap.exists_injOn_of_notMem_branchPoints {g d : ℕ} (f : StableMap g 0 d)
    {x : f.curve.carrier} (hx : f.toFun x ∉ branchPoints f.curve f.toFun) :
    x ∉ f.curve.branchSet ∧ ∃ U ∈ 𝓝 x, InjOn f.toFun U := by
  refine FixedMaps.exists_injOn_of_notMem_branchPoints f.mdifferentiable (fun hc => ?_) hx
  have h := f.stable x hc
  rwa [NodalCurve.specialSet, range_eq_empty, union_empty] at h

end FixedMaps

end GromovWitten

end
