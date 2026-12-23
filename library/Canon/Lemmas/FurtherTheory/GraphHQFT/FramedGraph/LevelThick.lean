/-
Maps that embed a part of space up to the levels on the boundary.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Boxes
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.PositiveFrame
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local
import Canon.Lemmas.Skein.InjectiveNearLine

/-!
# Thick maps near a level

A smooth map of the space between two levels with positive derivative at a point embeds a
neighbourhood of this point, also if the point is on a level and is sent to the boundary.

## Main result

* `FurtherTheory.GraphHQFT.exists_isThickOn_of_isPositiveFrame`: the criterion.
-/

open Set Filter RibbonGraphB
open FurtherTheorems.GraphHQFT (IsThickOn)
open scoped Manifold ContDiff Topology

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {T : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ}

/-- A derivative which is positive at a point within a part of space is positive near it. -/
theorem eventually_isPositiveFrame_within (hp : p ∈ within F)
    (hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ T (within F))
    (h : IsPositiveFrame fun i =>
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) p (coordVector i)) :
    ∀ᶠ q in 𝓝[within F] p, IsPositiveFrame fun i =>
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) q (coordVector i) := by
  refine (eventually_nhds_subtype_iff _ ⟨p, hp⟩ _).1 (eventually_isPositiveFrame
    (f := fun q : within F => T q) (v := fun i q =>
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within F) q (coordVector i)) (fun i => ?_) h)
  have h1 : Continuous fun q : within F =>
      (⟨q, coordVector i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    ((contMDiff_vectorSpace_iff_contDiff (V := fun _ => coordVector i)).2
      (contDiff_const (n := 0))).continuous.comp continuous_subtype_val
  exact ((hT.continuousOn_tangentMapWithin (by simp) (uniqueMDiffOn_within F)).comp_continuous h1
    fun q => q.2).continuousAt

/-- A smooth map of the space between the levels which is positive at a point and sends the levels
in `F` to the boundary embeds a neighbourhood of this point. -/
theorem exists_isThickOn_of_isPositiveFrame (hp : p ∈ within univ)
    (hpF : ∀ e, p.2.1 = level e → e ∈ F)
    (hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ T (within univ))
    (hb : ∀ q ∈ within univ, T q ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∃ e ∈ F, q.2.1 = level e)
    (h : IsPositiveFrame fun i =>
      mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (within univ) p (coordVector i)) :
    ∃ U ∈ 𝓝 p, IsThickOn W F T U := by
  have hc : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := by fun_prop
  have h1 : ∀ᶠ q in 𝓝 p, ∀ e, q.2.1 = level e → e ∈ F := by
    refine eventually_all.2 fun e => ?_
    by_cases he : p.2.1 = level e
    · exact .of_forall fun _ _ => hpF e he
    · exact (hc.continuousAt.eventually_ne he).mono fun q hq hq' => (hq hq').elim
  have h2 : within F =ᶠ[𝓝 p] within univ := by
    have h0 : ∀ᶠ q in 𝓝 p, false ∉ F → 0 ≤ q.2.1 := eventually_imp_distrib_left.2 fun hF =>
      (hc.continuousAt.eventually (lt_mem_nhds (lt_of_le_of_ne (hp.1 trivial)
        fun h0 => hF (hpF false h0.symm)))).mono fun _ h => le_of_lt h
    have h1 : ∀ᶠ q in 𝓝 p, true ∉ F → q.2.1 ≤ 1 := eventually_imp_distrib_left.2 fun hF =>
      (hc.continuousAt.eventually (gt_mem_nhds (lt_of_le_of_ne (hp.2 trivial)
        fun h0 => hF (hpF true h0)))).mono fun _ h => le_of_lt h
    filter_upwards [h0, h1] with q h0 h1
    exact propext ⟨fun h => ⟨fun _ => (em _).elim h.1 h0, fun _ => (em _).elim h.2 h1⟩,
      fun h => ⟨fun _ => h.1 trivial, fun _ => h.2 trivial⟩⟩
  obtain ⟨A, hA, hAi⟩ := Skein.exists_injOn_nhdsWithin_of_injective_mfderivWithin
    (convex_within univ) (uniqueMDiffOn_within univ).uniqueDiffOn (hT.of_le (by simp)) hp
    (IsPositiveFrame.injective h)
  obtain ⟨U, hU, hUp⟩ := eventually_iff_exists_mem.1 (h1.and (h2.eventually_nhds.and
    ((mem_nhdsWithin_iff_eventually.1 hA).and
      (eventually_nhdsWithin_iff.1 (eventually_isPositiveFrame_within hp hT h)))))
  have hw : ∀ q ∈ U, q ∈ within F → q ∈ within univ := fun q hq hqF =>
    (hUp q hq).2.1.self_of_nhds.mp hqF
  refine ⟨U, hU, hT.mono fun q hq => hw q hq.1 hq.2, fun q hq q' hq' he => hAi
    ((hUp q hq.1).2.2.1 (hw q hq.1 hq.2)) ((hUp q' hq'.1).2.2.1 (hw q' hq'.1 hq'.2)) he,
    fun q hq => ?_⟩
  obtain ⟨h1, h2, -, h3⟩ := hUp q hq.1
  have hqw := hw q hq.1 hq.2
  refine ⟨?_, hb q hqw, fun hi => ?_⟩
  · rw [mfderivWithin_congr_set h2]
    exact IsPositiveFrame.injective (h3 hqw)
  · have h4 : within univ ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 (mem_interior_within hqw
      fun e _ he => ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi)
        ((hb q hqw).2 ⟨e, h1 e he, he⟩))
    have h5 := h3 hqw
    rw [mfderivWithin_of_mem_nhds h4] at h5
    refine isPositiveFrame_iff_preservesAt.1 ?_
    convert h5 using 2 with i
    fin_cases i <;> rfl

end FurtherTheory.GraphHQFT
