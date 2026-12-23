import Canon.Published3.Covering.FoxCompletion
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Consistent choices of components

Let the components of the preimages of the open sets be a basis of the topology of a space.

* `Published3.FoxCompletion.isOpen_connectedComponentIn`: these components are open.
* `Published3.FoxCompletion.existsUnique_of_isProperMap`: if the map is proper, a consistent choice
  of components over the neighbourhoods of a point belongs to exactly one point.
-/

open Set Topology TopologicalSpace

namespace Published3.FoxCompletion

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {g : Y → Z}

/-- When the components of the preimages of open sets form a basis, they are open. -/
theorem isOpen_connectedComponentIn (hs : ∀ y, (𝓝 y).HasBasis (fun U : Set Z => IsOpen U ∧ g y ∈ U)
    (fun U => connectedComponentIn (g ⁻¹' U) y)) (y : Y) {U : Set Z} (hU : IsOpen U) :
    IsOpen (connectedComponentIn (g ⁻¹' U) y) :=
  isOpen_iff_mem_nhds.2 fun y' hy' => by
    rw [connectedComponentIn_eq hy']
    exact (hs y').mem_of_mem ⟨hU, show y' ∈ g ⁻¹' U from connectedComponentIn_subset _ _ hy'⟩

/-- A consistent choice of components of the preimages belongs to exactly one point, if the map is
proper and the components of the preimages are a basis of the topology. -/
theorem existsUnique_of_isProperMap [T1Space Y] (hg : IsProperMap g)
    (hs : ∀ y, (𝓝 y).HasBasis (fun U : Set Z => IsOpen U ∧ g y ∈ U)
      (fun U => connectedComponentIn (g ⁻¹' U) y)) {z : Z} {K : OpenNhdsOf z → Set Y}
    (hK : IsConsistent g K) : ∃! y, g y = z ∧ ∀ U, y ∈ K U := by
  choose x hx hxK using hK.1
  have hmem : ∀ U, ∀ y ∈ K U, K U = connectedComponentIn (g ⁻¹' U) y := fun U y hy =>
    (hxK U).trans (connectedComponentIn_eq (hxK U ▸ hy))
  let F : Filter Y := ⨅ U : OpenNhdsOf z, Filter.principal (K U)
  have hFU : ∀ U, K U ∈ F := fun U => Filter.mem_iInf_of_mem U (Filter.mem_principal_self _)
  have hF : F.NeBot := Filter.iInf_neBot_of_directed'
    (fun U V => ⟨U ⊓ V, Filter.principal_mono.2 (hK.2 inf_le_left),
      Filter.principal_mono.2 (hK.2 inf_le_right)⟩)
    fun U => Filter.principal_neBot_iff.2 ⟨x U, hxK U ▸ mem_connectedComponentIn (hx U)⟩
  have hFg : Filter.Tendsto g F (𝓝 z) := OpenNhdsOf.basis_nhds.tendsto_right_iff.2 fun U _ => by
    filter_upwards [hFU U] with y hy
    exact connectedComponentIn_subset (g ⁻¹' U) (x U) (hxK U ▸ hy)
  obtain ⟨y, hy, hyF⟩ := hg.clusterPt_of_mapClusterPt hFg.mapClusterPt
  subst hy
  have hyK : ∀ U, y ∈ K U := fun U => by
    obtain ⟨y', h1, h2⟩ := clusterPt_iff_nonempty.1 hyF
      ((hs y).mem_of_mem ⟨U.isOpen, U.mem⟩) (hFU U)
    rw [hmem U y' h2, ← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn U.mem
  refine ⟨y, ⟨rfl, hyK⟩, fun y' ⟨_, h⟩ => ?_⟩
  by_contra hne
  obtain ⟨U, hU, hUy⟩ := (hs y).mem_iff.1 (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
  exact hUy (hmem ⟨⟨U, hU.1⟩, hU.2⟩ y (hyK _) ▸ h ⟨⟨U, hU.1⟩, hU.2⟩) rfl

end Published3.FoxCompletion
