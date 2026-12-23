/-
Two-to-one maps onto simply connected spaces have two sections.
-/
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Lifting

/-!
# Two-to-one maps onto simply connected spaces

A continuous map of a compact Hausdorff space that is one-to-one near every point and has two points
over every point is a covering map.  If its target is simply connected, it is the projection of two
copies of the target.

## Main results

* `Published2.Links.DiscSlabs.isOpenMap_of_ncard_eq_two`: such a map is open.
* `Published2.Links.DiscSlabs.exists_two_sections`: such a map has two disjoint sections.
-/

open Set Topology Function

namespace Published2.Links.DiscSlabs

variable {E A : Type*} [TopologicalSpace E] [TopologicalSpace A] [CompactSpace E] [T2Space E]
  [T2Space A] {p : E → A}

/-- A continuous map of a compact Hausdorff space that is one-to-one near every point and has two
points over every point is open. -/
theorem isOpenMap_of_ncard_eq_two (hp : Continuous p) (h2 : ∀ a, (p ⁻¹' {a}).ncard = 2)
    (hloc : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U) : IsOpenMap p := by
  refine isOpenMap_iff_nhds_le.2 fun x N hN => ?_
  -- the other point over the image of `x`
  obtain ⟨y, hyx, hfib⟩ : ∃ y, x ≠ y ∧ p ⁻¹' {p x} = {x, y} := by
    obtain ⟨u, v, huv, h⟩ := ncard_eq_two.1 (h2 (p x))
    rcases h.subset (rfl : p x = p x) with rfl | rfl
    · exact ⟨v, huv, h⟩
    · exact ⟨u, huv.symm, h.trans (pair_comm _ _)⟩
  obtain ⟨Ux, Uy, hUx, hUy, hx, hy, hd⟩ := t2_separation hyx
  obtain ⟨W, hW, hWi⟩ := hloc y
  let Vx := interior (p ⁻¹' N) ∩ Ux
  let Vy := interior W ∩ Uy
  have hVx : IsOpen Vx := isOpen_interior.inter hUx
  have hVy : IsOpen Vy := isOpen_interior.inter hUy
  have hC : IsClosed (p '' (Vx ∪ Vy)ᶜ) :=
    ((hVx.union hVy).isClosed_compl.isCompact.image hp).isClosed
  refine Filter.mem_of_superset (hC.isOpen_compl.mem_nhds (x := p x) ?_) fun a ha => ?_
  · rintro ⟨z, hz, hzx⟩
    rcases hfib.subset hzx with rfl | rfl
    · exact hz (.inl ⟨mem_interior_iff_mem_nhds.2 hN, hx⟩)
    · exact hz (.inr ⟨mem_interior_iff_mem_nhds.2 hW, hy⟩)
  · obtain ⟨u, v, huv, h⟩ := ncard_eq_two.1 (h2 a)
    have hu : p u = a := h.superset (mem_insert _ _)
    have hv : p v = a := h.superset (mem_insert_of_mem _ rfl)
    have hmem {z : E} (hz : p z = a) : z ∈ Vx ∪ Vy := by_contra fun hn => ha ⟨z, hn, hz⟩
    rcases hmem hu with h1 | h1
    · exact hu ▸ (interior_subset h1.1 : u ∈ p ⁻¹' N)
    rcases hmem hv with h2 | h2
    · exact hv ▸ (interior_subset h2.1 : v ∈ p ⁻¹' N)
    exact absurd (hWi (interior_subset h1.1) (interior_subset h2.1) (hu.trans hv.symm)) huv

/-- **Two sections.** A continuous map of a compact Hausdorff space onto a simply connected space
that is one-to-one near every point and has two points over every point has two sections, and every
point lies on exactly one of them. -/
theorem exists_two_sections [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hp : Continuous p) (h2 : ∀ a, (p ⁻¹' {a}).ncard = 2) (hloc : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U) :
    ∃ s : Bool → C(A, E), (∀ b a, p (s b a) = a) ∧ (∀ a, s true a ≠ s false a) ∧
      ∀ x, ∃ b, s b (p x) = x := by
  have hopen := isOpenMap_of_ncard_eq_two hp h2 hloc
  have hlh : IsLocalHomeomorph p := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => by
    obtain ⟨U, hU, hUi⟩ := hloc x
    refine ⟨interior U, interior_mem_nhds.2 hU, ?_⟩
    exact .of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
      (injOn_iff_injective.1 (hUi.mono interior_subset)) (hopen.domRestrict isOpen_interior)
  have hcov : IsCoveringMapOn p univ := .of_isLocalHomeomorphOn hp hlh.isLocalHomeomorphOn
  have hlift {a : A} {x : E} (hx : p x = a) :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id A) (a₀ := a) hx fun _ => mem_univ _
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨u, v, huv, h⟩ := ncard_eq_two.1 (h2 a₀)
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hlift (x := u) (h.superset (mem_insert _ _))
  obtain ⟨t, ⟨ht₀, ht⟩, -⟩ := hlift (x := v) (h.superset (mem_insert_of_mem _ rfl))
  have hst (a : A) : s a ≠ t a := fun he =>
    huv (hs₀.symm.trans ((DFunLike.congr_fun ((hlift (congrFun hs a)).unique ⟨rfl, hs⟩
      ⟨he.symm, ht⟩) a₀).trans ht₀))
  refine ⟨fun b => bif b then s else t, fun b a => ?_, hst, fun x => ?_⟩
  · cases b
    exacts [congrFun ht a, congrFun hs a]
  · have hfib : {s (p x), t (p x)} = p ⁻¹' {p x} :=
      eq_of_subset_of_ncard_le (pair_subset (congrFun hs _) (congrFun ht _))
        (by rw [h2, ncard_pair (hst _)]) (finite_of_ncard_ne_zero (by rw [h2]; exact two_ne_zero))
    rcases hfib.superset (rfl : p x = p x) with h | h
    exacts [⟨true, h.symm⟩, ⟨false, h.symm⟩]

end Published2.Links.DiscSlabs
