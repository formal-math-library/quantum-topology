/-
A space glued from compact spaces along homeomorphisms.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

/-!
# Spaces covered by quotients

A space carries the finest topology for which given maps `q i : M i → F` are continuous, and two
points of the `M i` have the same image exactly when one of finitely many homeomorphisms carries
one to the other.  Then the maps are open, and `F` is Hausdorff if the `M i` are.

## Main results

* `GromovWitten.FixedMaps.isOpenMap_of_exists_homeomorph`
* `GromovWitten.FixedMaps.t2Space_of_finite_homeomorph`
-/

open Function Set Topology

namespace GromovWitten.FixedMaps

variable {I F : Type*} {M : I → Type*} [∀ i, TopologicalSpace (M i)] [TopologicalSpace F]
  {q : ∀ i, M i → F} {S : ∀ i j, Set (M i ≃ₜ M j)}

/-- The maps are open. -/
theorem isOpenMap_of_exists_homeomorph (hF : ∀ s, IsOpen s ↔ ∀ i, IsOpen (q i ⁻¹' s))
    (h : ∀ i j x y, q i x = q j y ↔ ∃ e ∈ S i j, e x = y) (i : I) : IsOpenMap (q i) := by
  refine fun U hU => (hF _).2 fun j => ?_
  have : q j ⁻¹' (q i '' U) = ⋃ e ∈ S i j, e '' U := by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion, h]
    exact ⟨fun ⟨x, hx, e, he, hxy⟩ => ⟨e, he, x, hx, hxy⟩,
      fun ⟨e, he, x, hx, hxy⟩ => ⟨x, hx, e, he, hxy⟩⟩
  rw [this]
  exact isOpen_biUnion fun e _ => e.isOpenMap U hU

/-- The space is Hausdorff. -/
theorem t2Space_of_finite_homeomorph [∀ i, T2Space (M i)]
    (hF : ∀ s, IsOpen s ↔ ∀ i, IsOpen (q i ⁻¹' s)) (hsurj : ∀ p, ∃ i x, q i x = p)
    (h : ∀ i j x y, q i x = q j y ↔ ∃ e ∈ S i j, e x = y) (hS : ∀ i j, (S i j).Finite) :
    T2Space F := by
  refine ⟨fun p p' hne => ?_⟩
  obtain ⟨i, x, rfl⟩ := hsurj p
  obtain ⟨j, y, rfl⟩ := hsurj p'
  have hxy : ∀ e ∈ S i j, ∀ᶠ z : M i × M j in 𝓝 x ×ˢ 𝓝 y, e z.1 ≠ z.2 := fun e he => by
    rw [← nhds_prod_eq]
    exact (isOpen_ne_fun (e.continuous.comp continuous_fst) continuous_snd).mem_nhds
      fun hxy => hne ((h ..).2 ⟨e, he, hxy⟩)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.1
    ((Filter.eventually_all_finite (hS i j)).2 hxy)
  obtain ⟨U', hU', hUo, hxU⟩ := mem_nhds_iff.1 hU
  obtain ⟨V', hV', hVo, hyV⟩ := mem_nhds_iff.1 hV
  refine ⟨q i '' U', q j '' V', isOpenMap_of_exists_homeomorph hF h i _ hUo,
    isOpenMap_of_exists_homeomorph hF h j _ hVo, mem_image_of_mem _ hxU, mem_image_of_mem _ hyV,
    disjoint_left.2 ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
  obtain ⟨e, he, rfl⟩ := (h ..).1 huv.symm
  exact hUV (hU' hu) (hV' hv) e he rfl

end GromovWitten.FixedMaps
