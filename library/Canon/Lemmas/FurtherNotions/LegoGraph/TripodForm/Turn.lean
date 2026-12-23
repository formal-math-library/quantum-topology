/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.Markings.Nonstandard
import Canon.Lemmas.FurtherTheory.Markings.DistinguishedCircle
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Legs

/-!
# Turning the tripod

A symmetry of the standard pair of pants permutes its boundary circles cyclically and carries the
standard tripod onto itself.  So each leg can be made the one to the outer circle.

## Main results

* `FurtherNotions.LegoGraph.exists_tripodRotation`: the symmetry of order three.
* `FurtherNotions.LegoGraph.exists_tripodTurn`: a symmetry which puts a given leg first.
-/

open Set Surface Surface.Planar BordismPresentation BordismPresentation.GenusZero
open BordismPresentation.SeamOrientation (triangle corner edge centre centre_mem centre_notMem_edge
  positive_of_isOrientationPreservingAt edge_subset)

noncomputable section

namespace FurtherNotions.LegoGraph

/-- Two descriptions of the triangle of the standard seams. -/
theorem triangle_eq : triangle = Markings.triangle := by
  ext z
  have h : z ∈ triangle ↔ SeamOrientation.gauge (SeamOrientation.ofPlane z) ≤ 1 :=
    ⟨fun ⟨w, hw, e⟩ => e ▸ (SeamOrientation.ofPlane_toPlane w).symm ▸ hw,
      fun h => ⟨_, h, SeamOrientation.toPlane_ofPlane z⟩⟩
  rw [h]
  simp only [SeamOrientation.gauge, SeamOrientation.form, SeamOrientation.ofPlane, max_le_iff,
    Markings.triangle, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    simp at h0 h1 h2
    refine ⟨by linarith, ?_⟩
    rcases abs_cases z.re with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  · rintro ⟨h0, h1⟩
    simp
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [le_abs_self z.re, neg_le_abs z.re]

/-- The legs of the standard tripod lie in the triangle of the standard seams. -/
theorem segment_subset_triangle {p : ℂ} (hp : p ∈ vertices 2 pantsHoles) :
    segment ℝ (-Complex.I) p ⊆ triangle := by
  rw [triangle_eq]
  refine Markings.convex_triangle.segment_subset ?_ (Markings.vertices_subset_triangle hp)
  norm_num [Markings.triangle]

/-- **Turning the tripod.**  A symmetry of the standard pair of pants permutes the boundary circles
cyclically and carries each leg of the standard tripod onto the next one. -/
theorem exists_tripodRotation : ∃ ρ : ℂ → ℂ, IsModelMap ρ 2 pantsHoles ∧
    ρ outerPoint = rightPoint ∧ ρ rightPoint = leftPoint ∧ ρ leftPoint = outerPoint ∧
      ∀ p ∈ vertices 2 pantsHoles,
        ρ '' segment ℝ (-Complex.I) p = segment ℝ (-Complex.I) (ρ p) := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  have hv : ∀ p ∈ vertices 2 pantsHoles, ρ p ∈ vertices 2 pantsHoles ∧ ρ (ρ (ρ p)) = p := by
    rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  have hρ : IsModelMap ρ 2 pantsHoles := by
    refine ⟨hc, hb, hbo, ho, fun C hC => ?_, fun p hp => (hv p hp).1⟩
    rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  have hverts : vertices 2 pantsHoles ⊆ holedDisc 2 pantsHoles :=
    FurtherTheory.vertices_subset_holedDisc pantsHoles_spec (by norm_num)
  have htri : triangle ⊆ holedDisc 2 pantsHoles := fun z hz =>
    (PantsParity.triangle_subset hz).elim (fun h => openHoledDisc_subset 2 _ h)
      fun h => hverts (PantsParity.range_corner ▸ h)
  have hcentre : centre ∈ openHoledDisc 2 pantsHoles :=
    (PantsParity.triangle_subset centre_mem).resolve_right fun ⟨k, hk⟩ =>
      centre_notMem_edge (k + 1)
        (hk ▸ PantsParity.corner_mem_edge_iff.2 (by fin_cases k <;> decide))
  -- the triangle of the seams goes to itself, so the turned tripod stays in the lower half
  have hmaps : MapsTo ρ triangle triangle := by
    refine FurtherTheory.DistinguishedCircle.mapsTo_triangle
      (positive_of_isOrientationPreservingAt (hc.mono htri) (hb.injOn.mono htri) (ho _ hcentre))
      fun k => ?_
    obtain ⟨l, hl⟩ : ρ '' edge k ∈ range edge := by
      rw [PantsParity.range_edge, ← hs]
      exact mem_image_of_mem _ (PantsParity.range_edge ▸ mem_range_self k)
    exact ⟨l, hl.symm.subset⟩
  have hleg : ∀ p ∈ vertices 2 pantsHoles, segment ℝ (-Complex.I) p ⊆ holedDisc 2 pantsHoles :=
    fun p hp => (segment_subset_triangle hp).trans htri
  have hturned : IsTripod (fun p => ρ '' segment ℝ (-Complex.I) (ρ (ρ p))) (ρ (-Complex.I)) := by
    have hv2 : ∀ p ∈ vertices 2 pantsHoles, ρ (ρ p) ∈ vertices 2 pantsHoles := fun p hp =>
      (hv _ (hv p hp).1).1
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp q hq hne => ?_⟩
    · have h := (isTripod_segment.isArc _ (hv2 p hp)).image (hc.mono (hleg _ (hv2 p hp)))
        (hb.injOn.mono (hleg _ (hv2 p hp)))
      rwa [(hv p hp).2] at h
    · rintro _ ⟨z, hz, rfl⟩
      rcases isTripod_segment.subset _ (hv2 p hp) hz with h | rfl
      · have him := triangle_eq ▸ hmaps (segment_subset_triangle (hv2 p hp) hz)
        exact Or.inl ⟨hbo.mapsTo h.1, lt_of_le_of_lt him.1 (by norm_num)⟩
      · exact Or.inr (hv p hp).2
    · rw [← hb.injOn.image_inter (hleg _ (hv2 p hp)) (hleg _ (hv2 q hq)),
        isTripod_segment.inter_eq _ (hv2 p hp) _ (hv2 q hq) fun e => hne ?_, image_singleton]
      rw [← (hv p hp).2, e, (hv q hq).2]
  obtain ⟨k, hk, hkL⟩ := exists_homeomorph_tripod hturned isTripod_segment
  have hkv : ∀ p ∈ vertices 2 pantsHoles, k p = p := fun p hp =>
    hk p fun h => (PantsModel.vertices_subset hp).2 (PantsModel.inner_eq ▸ h.1)
  have hkρ : ∀ p ∈ vertices 2 pantsHoles, (k ∘ ρ) p = ρ p := fun p hp => hkv _ (hv p hp).1
  refine ⟨k ∘ ρ, (isModelMap_of_forall_notMem hk).comp hρ, (hkρ _ ?_).trans v0,
    (hkρ _ ?_).trans v1, (hkρ _ ?_).trans v2, fun p hp => ?_⟩
  · simp [PantsModel.vertices_eq]
  · simp [PantsModel.vertices_eq]
  · simp [PantsModel.vertices_eq]
  · have h := hkL (ρ p) (hv p hp).1
    beta_reduce at h
    rwa [(hv p hp).2, ← image_comp, ← hkρ p hp] at h

/-- **Any leg can be the first one.**  A symmetry of the standard pair of pants carries the tripod
onto itself and the leg to the outer circle onto a given one. -/
theorem exists_tripodTurn {p : ℂ} (hp : p ∈ vertices 2 pantsHoles) : ∃ σ : ℂ → ℂ,
    IsModelMap σ 2 pantsHoles ∧
      (fun s => σ '' s) '' (segment ℝ (-Complex.I) '' vertices 2 pantsHoles) =
        segment ℝ (-Complex.I) '' vertices 2 pantsHoles ∧
      σ '' segment ℝ (-Complex.I) outerPoint = segment ℝ (-Complex.I) p := by
  obtain ⟨ρ, hρ, v0, v1, v2, hL⟩ := exists_tripodRotation
  have hid : IsModelMap id 2 pantsHoles :=
    isModelMap_of_forall_notMem (k := Homeomorph.refl ℂ) fun _ _ => rfl
  rw [PantsModel.vertices_eq] at hp hL ⊢
  simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, v0, v1, v2] at hL
  obtain ⟨l0, l2, l1⟩ := hL
  rcases hp with rfl | rfl | rfl
  · exact ⟨id, hid, by simp, by simp⟩
  · refine ⟨ρ ∘ ρ, hρ.comp hρ, ?_, by rw [image_comp, l0, l1]⟩
    simp only [image_insert_eq, image_singleton, image_comp, l0, l1, l2]
    ext s
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · refine ⟨ρ, hρ, ?_, l0⟩
    simp only [image_insert_eq, image_singleton, l0, l1, l2]
    ext s
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

end FurtherNotions.LegoGraph
