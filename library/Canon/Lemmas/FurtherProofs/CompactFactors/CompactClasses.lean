import Canon.Goldman.LiouvilleMeasure

/-!
# Classes of representations in a compact group

The representations of a group in a compact group are a closed set of maps, so their classes form a
compact space.

## Main results

* `Goldman.compactSpace_homConj`
-/

open CharacterVariety Topology

namespace Goldman

/-- The classes of representations in a compact group form a compact space. -/
theorem compactSpace_homConj (π G : Type*) [Group π] [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G] [T2Space G] :
    @CompactSpace (HomConj π G) (homConjTopology π G) := by
  let _ := homTopology π G
  have h : IsClosedEmbedding ((↑) : (π →* G) → π → G) :=
    ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, MonoidHom.isClosed_range_coe π G⟩
  have : CompactSpace (π →* G) := h.compactSpace
  exact Quotient.compactSpace

end Goldman
