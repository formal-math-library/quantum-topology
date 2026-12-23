/-
A surface with a region doubled carries the decomposed diagram.
-/
import Canon.Lemmas.Sutured.Decomposition.DoubledRegion
import Canon.Sutured.Floer.DecomposedDiagram

/-!
# The doubled surface as a decomposed diagram

The Riemann surface glued from the two pieces of a cut surface, with the lower circles lifted to the
first piece and the upper ones to the second, is the decomposed diagram of the region of the cut.

## Main definition

* `FurtherNotions.DecomposedDiagram.ofCut`: the decomposed diagram on any surface identified with the
  doubled one.
-/

open scoped Manifold ContDiff Topology
open Set Sutured

noncomputable section

namespace FurtherNotions

variable {S : Type} [TopologicalSpace S] (C : SurfaceCut S)

/-- The copy of the region in the first piece. -/
def firstCopy : Set C.Decomposed := C.liftA '' (Subtype.val ⁻¹' C.region)

/-- The copy of the region in the second piece. -/
def secondCopy : Set C.Decomposed := C.liftB '' (Subtype.val ⁻¹' C.region)

/-- Over the region there are the two copies. -/
theorem preimage_proj_region : C.proj ⁻¹' C.region = firstCopy C ∪ secondCopy C := by
  ext z
  constructor
  · intro hz
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, by simpa using hz, rfl⟩
    · exact Or.inr ⟨y, by simpa using hz, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · simpa using hx
    · simpa using hy

/-- The two copies are disjoint. -/
theorem disjoint_firstCopy_secondCopy : Disjoint (firstCopy C) (secondCopy C) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hyx⟩
  exact (C.liftA_eq_liftB_iff.1 hyx.symm).2 hx

/-- The first copy is what the second piece leaves over the region. -/
theorem firstCopy_eq : firstCopy C = C.proj ⁻¹' C.region \ range C.liftB := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa using hx, ?_⟩
    rintro ⟨y, hyx⟩
    exact (C.liftA_eq_liftB_iff.1 hyx.symm).2 hx
  · rintro ⟨hz, hzB⟩
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, by simpa using hz, rfl⟩
    · exact absurd ⟨y, rfl⟩ hzB

/-- The second copy is what the first piece leaves over the region. -/
theorem secondCopy_eq : secondCopy C = C.proj ⁻¹' C.region \ range C.liftA := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simpa using hy, ?_⟩
    rintro ⟨x, hxy⟩
    obtain ⟨h, h'⟩ := C.liftA_eq_liftB_iff.1 hxy
    exact h' (h ▸ hy)
  · rintro ⟨hz, hzA⟩
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact absurd ⟨x, rfl⟩ hzA
    · exact ⟨y, by simpa using hz, rfl⟩

/-- The first copy is closed. -/
theorem isClosed_firstCopy : IsClosed (firstCopy C) := by
  rw [firstCopy_eq]
  exact (C.isClosed_region.preimage C.continuous_proj).sdiff
    C.gluing.isOpenEmbedding_inr.isOpen_range

/-- The second copy is closed. -/
theorem isClosed_secondCopy : IsClosed (secondCopy C) := by
  rw [secondCopy_eq]
  exact (C.isClosed_region.preimage C.continuous_proj).sdiff
    C.gluing.isOpenEmbedding_inl.isOpen_range

/-- The projection identifies the first copy with the region without the second edges. -/
theorem bijOn_firstCopy : BijOn C.proj (firstCopy C) (C.region \ C.edgeB) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by simpa using hx, by rw [C.proj_liftA]; exact x.2⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ h
    exact congrArg C.liftA (Subtype.ext (by simpa using h))
  · rintro p ⟨hp, hpB⟩
    exact ⟨C.liftA ⟨p, hpB⟩, ⟨_, hp, rfl⟩, C.proj_liftA _⟩

/-- The projection identifies the second copy with the region without the first edges. -/
theorem bijOn_secondCopy : BijOn C.proj (secondCopy C) (C.region \ C.edgeA) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨by simpa using hy, by rw [C.proj_liftB]; exact y.2⟩
  · rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ h
    exact congrArg C.liftB (Subtype.ext (by simpa using h))
  · rintro p ⟨hp, hpA⟩
    exact ⟨C.liftB ⟨p, hpA⟩, ⟨_, hp, rfl⟩, C.proj_liftB _⟩

/-- The projection is one to one over the outside of the region. -/
theorem bijOn_proj_outside : BijOn C.proj (C.proj ⁻¹' C.region)ᶜ C.regionᶜ := by
  have hu : ∀ p ∉ C.region, ∃! z, C.proj z = p := fun p hp =>
    C.existsUnique_proj_eq fun h => hp (interior_subset h)
  refine ⟨fun z hz => hz, fun z hz w _ h => ?_, fun p hp => ?_⟩
  · exact (hu _ hz).unique rfl h.symm
  · obtain ⟨z, hz, -⟩ := hu p hp
    exact ⟨z, by rw [mem_compl_iff, mem_preimage, hz]; exact hp, hz⟩

/-- The lift to the first piece of a set that misses the second edges is all that lies over it but
the second copy. -/
theorem image_liftA_eq {a : Set S} (ha : Disjoint a C.edgeB) :
    C.liftA '' (Subtype.val ⁻¹' a) = C.proj ⁻¹' a \ secondCopy C := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨by simpa using hx, ?_⟩
    rintro ⟨y, hy, hyx⟩
    obtain ⟨h, h'⟩ := C.liftA_eq_liftB_iff.1 hyx.symm
    exact h' (h ▸ hy)
  · rintro ⟨hz, hzB⟩
    have hz' : C.proj z ∉ C.edgeB := fun h => Set.disjoint_left.1 ha hz h
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨x, by simpa using hz, rfl⟩
    · have hy : (y : S) ∉ C.region := fun h => hzB ⟨y, h, rfl⟩
      rw [mem_preimage, C.proj_liftB] at hz
      rw [C.proj_liftB] at hz'
      exact ⟨⟨y, hz'⟩, hz, C.liftA_eq_liftB_iff.2 ⟨rfl, hy⟩⟩

/-- The lift to the second piece of a set that misses the first edges is all that lies over it but
the first copy. -/
theorem image_liftB_eq {b : Set S} (hb : Disjoint b C.edgeA) :
    C.liftB '' (Subtype.val ⁻¹' b) = C.proj ⁻¹' b \ firstCopy C := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨by simpa using hy, ?_⟩
    rintro ⟨x, hx, hxy⟩
    exact (C.liftA_eq_liftB_iff.1 hxy).2 hx
  · rintro ⟨hz, hzA⟩
    have hz' : C.proj z ∉ C.edgeA := fun h => Set.disjoint_left.1 hb hz h
    rcases C.exists_lift z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : (x : S) ∉ C.region := fun h => hzA ⟨x, h, rfl⟩
      rw [mem_preimage, C.proj_liftA] at hz
      rw [C.proj_liftA] at hz'
      exact ⟨⟨x, hz'⟩, hz, (C.liftA_eq_liftB_iff.2 ⟨rfl, hx⟩).symm⟩
    · exact ⟨y, by simpa using hz, rfl⟩

/-- **The doubled surface.**  Curves on a surface that is identified with the doubled surface of a
cut, in such a way that the lower ones are the lifts to the first piece and the upper ones those to
the second, are the decomposed diagram of the region of the cut. -/
def DecomposedDiagram.ofCut [ChartedSpace ℂ S] [RiemannSurface S] {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] {ι ι' : Type*} {α β : ι → Set S}
    {α' β' : ι' → Set S'} (hP : IsSubsurface C.region)
    (hf : frontier C.region = C.edgeA ∪ C.edgeB) (hc : HasCorners C.region C.edgeA C.edgeB)
    (hα : ∀ i, Disjoint (α i) C.edgeB)
    (hβ : ∀ i, Disjoint (β i) C.edgeA) (e : S' ≃ₜ C.Decomposed)
    (he : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (C.proj ∘ e))
    (hα' : range α' = range fun i => e ⁻¹' (C.liftA '' (Subtype.val ⁻¹' α i)))
    (hβ' : range β' = range fun i => e ⁻¹' (C.liftB '' (Subtype.val ⁻¹' β i))) :
    DecomposedDiagram α β α' β' where
  region := C.region
  edgeA := C.edgeA
  edgeB := C.edgeB
  copyA := e ⁻¹' firstCopy C
  copyB := e ⁻¹' secondCopy C
  proj := C.proj ∘ e
  isSubsurface := hP
  frontier_region := hf
  isClosed_edges := ⟨C.isClosed_edgeA, C.isClosed_edgeB⟩
  disjoint_edges := C.disjoint_edges
  hasCorners := hc
  disjoint_lower := hα
  disjoint_upper := hβ
  isLocalDiffeomorph := he
  bijOn_outside := (bijOn_proj_outside C).comp
    ⟨fun _ hz => hz, e.injective.injOn, fun w hw => ⟨e.symm w, by
      simpa [preimage_comp] using hw, e.apply_symm_apply w⟩⟩
  preimage_region := by rw [preimage_comp, preimage_proj_region, preimage_union]
  isClosed_copies := ⟨(isClosed_firstCopy C).preimage e.continuous,
    (isClosed_secondCopy C).preimage e.continuous⟩
  disjoint_copies := (disjoint_firstCopy_secondCopy C).preimage e
  bijOn_copyA := (bijOn_firstCopy C).comp
    ⟨fun _ hz => hz, e.injective.injOn, fun w hw => ⟨e.symm w, by simpa using hw,
      e.apply_symm_apply w⟩⟩
  bijOn_copyB := (bijOn_secondCopy C).comp
    ⟨fun _ hz => hz, e.injective.injOn, fun w hw => ⟨e.symm w, by simpa using hw,
      e.apply_symm_apply w⟩⟩
  range_lower := by
    rw [hα']
    refine congrArg range (funext fun i => ?_)
    rw [image_liftA_eq C (hα i), preimage_sdiff, preimage_comp]
  range_upper := by
    rw [hβ']
    refine congrArg range (funext fun i => ?_)
    rw [image_liftB_eq C (hβ i), preimage_sdiff, preimage_comp]

end FurtherNotions
