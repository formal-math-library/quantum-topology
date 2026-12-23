/-
The components of a covering of a connected space.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Covering.Quotient

/-!
# The components of a covering

The group of a covering of a connected space permutes the components of the total space
transitively.

## Main results

* `IsQuotientCoveringMap.exists_smul_mem_connectedComponent`
-/

open Set Topology

/-- **The group of a covering of a connected space permutes the components transitively.** -/
theorem IsQuotientCoveringMap.exists_smul_mem_connectedComponent {X Y G : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [TopologicalSpace Y] [PreconnectedSpace Y]
    [Group G] [MulAction G X] {f : X → Y} (hf : IsQuotientCoveringMap f G) (x y : X) :
    ∃ g : G, g • x ∈ connectedComponent y := by
  have := hf.toContinuousConstSMul
  have h1 : IsOpen (f '' connectedComponent y) :=
    hf.isOpenQuotientMap.isOpenMap _ isOpen_connectedComponent
  have h2 : IsClosed (f '' connectedComponent y) := by
    rw [← isOpen_compl_iff, ← hf.toIsQuotientMap.isOpen_preimage, isOpen_iff_mem_nhds]
    intro z hz
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := z))] with w hw
    rintro ⟨c, hc, hcw⟩
    obtain ⟨g, rfl⟩ := hf.apply_eq_iff_mem_orbit.1 hcw
    refine hz ⟨g • z, ?_, hf.map_smul g⟩
    have h3 := (isPreconnected_connectedComponent (x := z)).image (fun x => g • x)
      (continuous_const_smul g).continuousOn
    rw [connectedComponent_eq hc]
    exact h3.subset_connectedComponent (mem_image_of_mem _ hw)
      (mem_image_of_mem _ mem_connectedComponent)
  obtain ⟨c, hc, hcx⟩ := (IsClopen.eq_univ ⟨h2, h1⟩ ⟨_, mem_image_of_mem f
    mem_connectedComponent⟩).superset (mem_univ (f x))
  obtain ⟨g, rfl⟩ := hf.apply_eq_iff_mem_orbit.1 hcx
  exact ⟨g, hc⟩
