/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.IsotopyEdge
import Canon.Lemmas.Teichmuller.Penner.MappingClassMap

/-!
# The ends of the edges of an ideal triangulation

The corners of the faces of an ideal triangulation of a punctured surface are at its punctures,
every puncture is at a corner, and a side of a face runs from the puncture of one corner to that of
the next.

## Main results

* `FurtherTheorems.PennerBundle.exists_cornerPuncture`: the punctures at the corners.
-/

open Topology Filter Set Teichmuller Surface

namespace FurtherTheorems.PennerBundle

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- **The punctures at the corners** of the faces: they are all the punctures, and the side `k` of a
face runs from the puncture of the corner `k` to that of the corner `k + 1`. -/
theorem exists_cornerPuncture (hS : IsPuncturedSurface ι g n) (T : IdealTriangulation S F E) :
    ∃ pt : F → Fin 3 → Puncture ι, (∀ q, ∃ f k, pt f k = q) ∧
      ∀ f k, ∃ a : C(ℝ, S), IsEmbedding a ∧ range a = T.edgeSet (T.side f k) ∧
        Tendsto (fun t => ι (a t)) atBot (𝓝 (pt f k).1) ∧
        Tendsto (fun t => ι (a t)) atTop (𝓝 (pt f (k + 1)).1) := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have := T.finite_faces
  have hP : ((range ι)ᶜ).Finite := hS.2.2.1
  have hj : IsOpenEmbedding fun z => ι (T.toHomeomorph z) :=
    hS.2.1.comp T.toHomeomorph.isOpenEmbedding
  have hr : (range fun z => ι (T.toHomeomorph z)) = ((range ι)ᶜ)ᶜ := by
    rw [compl_compl]
    exact T.toHomeomorph.surjective.range_comp ι
  let pt : F → Fin 3 → Puncture ι := fun f k =>
    ⟨IdealRealization.cornerLimit hP hj hr (f, k),
      IdealRealization.cornerLimit_mem hP hj hr (f, k)⟩
  refine ⟨pt, fun q => ?_, fun f k => ?_⟩
  · have hd : Dense (range fun z => ι (T.toHomeomorph z)) := fun x => by
      rw [hr, compl_compl]
      by_cases hx : x ∈ range ι
      · exact subset_closure hx
      have := neBot_comap_puncture hS ⟨x, hx⟩
      exact mem_closure_of_tendsto (f := ι) tendsto_comap (Eventually.of_forall mem_range_self)
    obtain ⟨⟨f, k⟩, h⟩ := IdealRealization.exists_cornerLimit_eq hP hj hr hd (p := q.1) q.2
    exact ⟨f, k, Subtype.ext h⟩
  let θ : ℝ → Ioo (0 : ℝ) 1 := fun t =>
    ⟨Real.sigmoid t, Real.sigmoid_pos t, Real.sigmoid_lt_one t⟩
  have hθ : IsEmbedding θ := IsEmbedding.of_comp (continuous_sigmoid.subtype_mk _)
    FareySet.continuous_toUnitInterval
    (by simpa [Function.comp_def, FareySet.toUnitInterval, θ] using! isEmbedding_sigmoid)
  have hsurj : Function.Surjective θ := fun s => by
    have hs : FareySet.toUnitInterval s ∈ range unitInterval.sigmoid := by
      rw [unitInterval.range_sigmoid]
      exact s.2
    obtain ⟨t, ht⟩ := hs
    exact ⟨t, Subtype.ext (congrArg Subtype.val ht :)⟩
  have hemb := (FareySet.isClosedEmbedding_edgeArc T f k).isEmbedding.comp hθ
  have h0 : Tendsto θ atBot (comap Subtype.val (𝓝 0)) :=
    tendsto_comap_iff.2 Real.tendsto_sigmoid_atBot
  have h1 : Tendsto θ atTop (comap Subtype.val (𝓝 1)) :=
    tendsto_comap_iff.2 Real.tendsto_sigmoid_atTop
  refine ⟨⟨_, hemb.continuous⟩, hemb, ?_, ?_, ?_⟩
  · rw [← FareySet.range_edgeArc]
    exact hsurj.range_comp (FareySet.edgeArc T f k)
  · exact ((IdealRealization.tendsto_cornerLimit hP hj hr (f, k)).comp
      (FareySet.tendsto_sideArc_zero k)).comp h0
  · exact ((IdealRealization.tendsto_cornerLimit hP hj hr (f, k + 1)).comp
      (FareySet.tendsto_sideArc_one k)).comp h1

end FurtherTheorems.PennerBundle
