/-
Continuous families of homeomorphisms of a locally compact, locally connected space.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Families of homeomorphisms of a space that need not be compact

Let `h t` be a family of homeomorphisms of a locally compact, locally connected Hausdorff space,
continuous in the parameter and the point.

* `FurtherNotions.OpenSurface.continuous_symm_apply`: the inverses form a continuous family (Arens).
* `FurtherNotions.OpenSurface.continuous_onePointCongr`: if the parameters form a compact space, the
  family extends continuously to the one-point compactification.
-/

open Set Topology Filter

namespace FurtherNotions.OpenSurface

variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [T2Space S]
  [LocallyCompactSpace S] [LocallyConnectedSpace S]

/-- The inverses of a continuous family of homeomorphisms of a locally compact, locally connected
Hausdorff space form a continuous family. -/
theorem continuous_symm_apply (h : T → S ≃ₜ S) (hc : Continuous fun x : T × S => h x.1 x.2) :
    Continuous fun x : T × S => (h x.1).symm x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, y₀⟩
  intro O hO
  obtain ⟨K, hK, hKO, hKc⟩ := LocallyCompactSpace.local_compact_nhds _ _ hO
  have hF : IsCompact (K \ interior K) := hKc.diff isOpen_interior
  have hy₀ : (h t₀).symm y₀ ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  -- the boundary of the compact neighbourhood stays off a neighbourhood of the point
  obtain ⟨N, hN, hNF, hNc⟩ := LocallyCompactSpace.local_compact_nhds y₀
    ((h t₀ '' (K \ interior K))ᶜ)
    ((hF.image (h t₀).continuous).isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨x, hx, rfl⟩
      exact hx.2 (by simpa using hy₀)))
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K \ interior K, h t x ∉ N :=
    hF.eventually_forall_of_forall_eventually fun x hx =>
      hc.continuousAt.eventually_mem (hNc.isClosed.isOpen_compl.mem_nhds fun hx' =>
        hNF hx' ⟨x, hx, rfl⟩)
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVN⟩ :=
    (LocallyConnectedSpace.open_connected_basis y₀).mem_iff.1 hN
  have h2 : ∀ᶠ t in 𝓝 t₀, h t ((h t₀).symm y₀) ∈ V :=
    (hc.comp (Continuous.prodMk_left ((h t₀).symm y₀))).continuousAt.eventually_mem
      (hVo.mem_nhds (by simpa using hyV))
  -- so the preimages of a connected neighbourhood stay in the compact one
  rw [mem_map]
  filter_upwards [(h1.and h2).prod_nhds (hVo.mem_nhds hyV)] with ⟨t, y⟩ ⟨⟨ht1, ht2⟩, hy⟩
  refine hKO (interior_subset ((hVc.isPreconnected.image (h t).symm
    (h t).symm.continuous.continuousOn).subset_of_closure_inter_subset isOpen_interior
      ⟨_, ⟨_, ht2, (h t).symm_apply_apply _⟩, hy₀⟩ ?_ (mem_image_of_mem _ hy)))
  rintro _ ⟨hx, z, hz, rfl⟩
  by_contra hzK
  exact ht1 _ ⟨hKc.isClosed.closure_interior_subset hx, hzK⟩ (by simpa using hVN hz)

/-- A continuous family of homeomorphisms of a locally compact, locally connected Hausdorff space,
with a compact space of parameters, extends continuously to the one-point compactification. -/
theorem continuous_onePointCongr [CompactSpace T] (h : T → S ≃ₜ S)
    (hc : Continuous fun x : T × S => h x.1 x.2) :
    Continuous fun x : T × OnePoint S => (h x.1).onePointCongr x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  induction x₀ using OnePoint.rec with
  | coe x =>
    have h1 : IsOpenEmbedding (Prod.map id ((↑) : S → OnePoint S) : T × S → T × OnePoint S) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (h1.continuousAt_iff (x := (t₀, x))).1 ?_
    exact (OnePoint.continuous_coe.comp hc).continuousAt
  | infty =>
    intro O hO
    obtain ⟨K, ⟨-, hKc⟩, hKO⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hO
    -- only the points of a compact set come into `K`
    have hC : IsCompact ((fun x : T × S => (h x.1).symm x.2) '' univ ×ˢ K) :=
      (isCompact_univ.prod hKc).image (continuous_symm_apply h hc)
    rw [mem_map]
    refine mem_of_superset (prod_mem_nhds univ_mem (OnePoint.hasBasis_nhds_infty.mem_of_mem
      ⟨hC.isClosed, hC⟩)) ?_
    rintro ⟨t, _⟩ ⟨-, ⟨x, hx, rfl⟩ | rfl⟩
    · refine hKO (Or.inl ⟨h t x, fun hxK => hx ⟨(t, h t x), ⟨mem_univ t, hxK⟩, ?_⟩, rfl⟩)
      exact (h t).symm_apply_apply x
    · exact (mem_of_mem_nhds hO : (OnePoint.infty : OnePoint S) ∈ O)

end FurtherNotions.OpenSurface
