/-
The topology of a space of germs.
-/
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Topologies from local sections

Let `p : E → Y` be a map to a topological space, and let `s i : J i → E` be maps for which the maps
`p ∘ s i` are open embeddings.  If the images of the `s i` cover `E` and each two of them that meet
in a point agree near it, then there is one topology on `E` for which the `s i` are open embeddings,
and `p` is a local homeomorphism.

## Main definitions

* `sectionTopology s`: the finest topology for which the maps `s i` are continuous.
-/

open Set Filter Topology

namespace FurtherProofs.GraphManifold

universe u

variable {ι : Type*} {J : ι → Type*} [∀ i, TopologicalSpace (J i)] {E Y : Type*}
  [TopologicalSpace Y] {s : ∀ i, J i → E} {p : E → Y}

/-- The finest topology for which the maps `s i` are continuous. -/
@[instance_reducible]
def sectionTopology (s : ∀ i, J i → E) : TopologicalSpace E :=
  ⨆ i, .coinduced (s i) inferInstance

/-- Maps that meet only in open sets are open embeddings. -/
theorem isOpenEmbedding_sectionTopology (hp : ∀ i, IsOpenEmbedding (p ∘ s i))
    (hs : ∀ i k (x : J i) (y : J k), s i x = s k y → ∀ᶠ z in 𝓝 y, s k z ∈ range (s i)) (i : ι) :
    let _ := sectionTopology s
    IsOpenEmbedding (s i) := by
  let _ := sectionTopology s
  refine .of_continuous_injective_isOpenMap
    (continuous_iff_coinduced_le.2 (le_iSup (fun i => TopologicalSpace.coinduced (s i) _) i))
    (hp i).injective.of_comp fun U hU => isOpen_iSup_iff.2 fun k => isOpen_coinduced.2
      (isOpen_iff_mem_nhds.2 ?_)
  rintro y ⟨x, hx, he⟩
  filter_upwards [hs i k x y he, (hp k).continuous.continuousAt.preimage_mem_nhds
    (((hp i).isOpenMap U hU).mem_nhds ⟨x, hx, congrArg p he⟩)] with z ⟨x', h'⟩ ⟨x'', hx'', h''⟩
  obtain rfl := (hp i).injective (h''.trans (congrArg p h').symm)
  exact ⟨x'', hx'', h'⟩

/-- A map is a local homeomorphism if it is so on the images of open embeddings that cover. -/
theorem isLocalHomeomorph_of_forall_mem_range {E : Type u} [TopologicalSpace E] {p : E → Y}
    (h : ∀ e, ∃ (J : Type u) (_ : TopologicalSpace J) (s : J → E), IsOpenEmbedding s ∧
      IsLocalHomeomorph (p ∘ s) ∧ e ∈ range s) : IsLocalHomeomorph p := fun e => by
  obtain ⟨J, _, s, hs, hp, x, rfl⟩ := h e
  exact (IsLocalHomeomorph.isLocalHomeomorphOn hp (s := univ)).of_comp_right
    hs.isLocalHomeomorph.isLocalHomeomorphOn _ ⟨x, mem_univ x, rfl⟩

end FurtherProofs.GraphManifold
