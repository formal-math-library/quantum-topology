/-
Stable maps of degree zero.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Unstable

/-!
# Stable maps of degree zero

A stable map of degree `0` to the sphere is constant on the components of its domain, so that the
domain is a stable curve.

## Main results

* `GromovWitten.FixedMaps.StableMap.toFun_eq_of_degree_zero`
* `GromovWitten.FixedMaps.StableMap.two_lt_of_degree_zero`
-/

open Filter Set StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.FixedMaps.StableMap

variable {g n : ℕ}

/-- A stable map of degree `0` is constant on each component. -/
theorem toFun_eq_of_degree_zero (f : StableMap g n 0) {x y : f.curve.carrier}
    (h : y ∈ connectedComponent x) : f.toFun y = f.toFun x := by
  by_contra hne
  have h1 : (f.toFun '' connectedComponent x).Infinite :=
    (isPreconnected_connectedComponent.image _
      f.mdifferentiable.continuous.continuousOn).infinite_of_nontrivial
        ⟨_, mem_image_of_mem _ h, _, mem_image_of_mem _ mem_connectedComponent, hne⟩
  obtain ⟨_, ⟨z, -, rfl⟩, hz⟩ := (h1.sdiff (f.finite_ncard_ne.union
    (RiemannSurfaceFibre.finite_not_simple_value f.mdifferentiable))).nonempty
  have h2 : (f.toFun ⁻¹' {f.toFun z}).Finite := by
    refine (isClosed_singleton.preimage f.mdifferentiable.continuous).isCompact.finite
      (isDiscrete_iff_nhdsWithin.2 fun w hw => ?_)
    obtain ⟨U, hU, hinj⟩ : ∃ U ∈ 𝓝 w, InjOn f.toFun U := by
      by_contra! h3
      exact hz (.inr ⟨w, hw, h3⟩)
    refine le_antisymm (le_pure_iff.2 ?_) (pure_le_nhdsWithin hw)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hU] with v hv hvU
    exact hinj hvU (mem_of_mem_nhds hU) (hv.trans hw.symm)
  refine hz (.inl ?_)
  exact ((ncard_pos h2).2 ⟨z, rfl⟩).ne'

/-- The domain of a stable map of degree `0` is stable. -/
theorem two_lt_of_degree_zero (f : StableMap g n 0) : 2 < 2 * g + n := by
  by_contra! h
  refine (isEmpty_moduli_of_le_two h).false (.mk
    { carrier := f.curve.carrier
      compactSpace := inferInstance
      nodes := f.curve.nodes
      node := f.curve.node
      mark := f.curve.mark
      injective_branch := f.curve.injective_branch
      injective_mark := f.curve.injective_mark
      mark_ne_branch := f.curve.mark_ne_branch
      connected := f.connected
      genus_eq := f.genus_eq
      stable := fun x _ => ?_ })
  have h1 := f.stable x fun y hy => f.toFun_eq_of_degree_zero hy
  have h2 : (f.curve.specialSet ∩ connectedComponent x).ncard ≤
      Nat.card {i // f.curve.mark i ∈ connectedComponent x} +
        Nat.card {p // f.curve.branch p ∈ connectedComponent x} := by
    rw [NodalCurve.specialSet, union_inter_distrib_right, add_comm]
    refine (ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (ncard_le_ncard ?_ (toFinite _)).trans
        (ncard_image_le (f := f.curve.branch)
          (s := {p | f.curve.branch p ∈ connectedComponent x}) (toFinite _))
      rintro _ ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, hp, rfl⟩
    · refine (ncard_le_ncard ?_ (toFinite _)).trans
        (ncard_image_le (f := f.curve.mark)
          (s := {i | f.curve.mark i ∈ connectedComponent x}) (toFinite _))
      rintro _ ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, hp, rfl⟩
  exact (by omega : 3 - 2 * Surface.genus (connectedComponent x) ≤ _).trans h2

end GromovWitten.FixedMaps.StableMap
