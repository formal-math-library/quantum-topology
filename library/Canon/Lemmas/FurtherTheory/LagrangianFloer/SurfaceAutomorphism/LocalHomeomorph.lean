/-
Locally injective continuous maps between manifolds of one dimension.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Locally injective maps between manifolds

By invariance of domain a continuous map between manifolds of one dimension that is locally
injective is a local homeomorphism.

## Main results

* `FurtherTheory.LagrangianFloer.isLocalHomeomorph_of_injOn`
-/

open Function Set Topology

namespace FurtherTheory.LagrangianFloer

/-- A continuous map between manifolds modelled on one space `E` that is locally injective is a
local homeomorphism. -/
theorem isLocalHomeomorph_of_injOn (E : Type*) {M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace E N] {f : M → N} (hf : Continuous f)
    (h : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U) : IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro x
  obtain ⟨U, hU, hi⟩ := h x
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hc : Continuous (V.domRestrict f) := hf.comp continuous_subtype_val
  have hi' : Injective (V.domRestrict f) := injOn_iff_injective.1 (hi.mono hVU)
  exact ⟨V, hV.mem_nhds hxV, .of_continuous_injective_isOpenMap hc hi' <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := E) rfl continuous_id injective_id
      (fun p => ⟨(hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans (chartAt E p.1),
        by simp⟩) (fun q => ⟨chartAt E q, mem_chart_source E q⟩) hc hi'⟩

end FurtherTheory.LagrangianFloer
