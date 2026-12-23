import Canon.Lemmas.Topology.CircleMaps

/-!
# The boundary circles of a surface of type `(g, n, 0)`

* `FurtherProofs.DInvariant.BordismPresentation.Markings.range_eq_of_subset`: an embedded circle
  inside another is all of it. -/

noncomputable section

open Set Topology Metric Function

namespace FurtherProofs.DInvariant.BordismPresentation.Markings

variable {X : Type*} [TopologicalSpace X]

/-- An embedded circle inside an embedded circle is all of it. -/
theorem range_eq_of_subset [T2Space X] {γ δ : Circle → X} (hγ : Continuous γ) (hγi : Injective γ)
    (hδ : Continuous δ) (hδi : Injective δ) (h : range δ ⊆ range γ) : range δ = range γ := by
  have hemb := (hγ.isClosedEmbedding hγi).isEmbedding
  let f : Circle → Circle := fun z => hemb.toHomeomorph.symm ⟨δ z, h (mem_range_self z)⟩
  have hf : ∀ z, γ (f z) = δ z := fun z =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨δ z, h (mem_range_self z)⟩)
  have hfc : Continuous f := hemb.toHomeomorph.symm.continuous.comp (hδ.subtype_mk _)
  have hfs := Circle.surjective_of_continuous_of_injective hfc
    fun z w e => hδi (by rw [← hf z, ← hf w, e])
  refine h.antisymm ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, rfl⟩ := hfs z
  exact ⟨w, (hf w).symm⟩

end FurtherProofs.DInvariant.BordismPresentation.Markings
