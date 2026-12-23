/-
Simple diagrams and crosscut moves in an open part of a space.
-/
import Canon.Lemmas.MarkedSurface.Moves.Crosscut
import Canon.Lemmas.MarkedSurface.TorusDoubleLoop
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Union.Lamination

/-!
# Simple diagrams and crosscut moves in an open part

Let `j` be an open embedding of a Hausdorff space `S` in a space `X`.

* `FurtherNotions.OpenSurface.isSimpleDiagram_image_iff`: simple diagrams of `S` and their images.
* `FurtherNotions.OpenSurface.isCrosscutMove_preimage`: a crosscut move in a disc of `S` is a move of
  subsets of `S`.
* `FurtherNotions.OpenSurface.exists_homeomorph_of_mapsTo`: a homeomorphism of `X` that keeps an open
  part of `S`, and moves only the points of a compact subset there, gives a homeomorphism of `S`.
-/

open Set Topology MarkedSurface

namespace FurtherNotions.OpenSurface

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {j : S → X}

/-- A homeomorphism of a space that keeps an open part of an open subspace, and moves only the
points of a compact subset of that part, is there the restriction of a homeomorphism of the subspace
that fixes all other points. -/
theorem exists_homeomorph_of_mapsTo [T2Space S] (hj : IsOpenEmbedding j) (g : X ≃ₜ X) {U C : Set S}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) (hg : ∀ x ∈ U, g (j x) ∈ j '' U)
    (hg' : ∀ x ∈ U, g.symm (j x) ∈ j '' U) (hgC : ∀ x ∈ U, x ∉ C → g (j x) = j x) :
    ∃ G : S ≃ₜ S, (∀ x ∈ U, j (G x) = g (j x)) ∧ ∀ x, x ∉ C → G x = x := by
  have key : ∀ g : X ≃ₜ X, (∀ x ∈ U, g (j x) ∈ j '' U) → (∀ x ∈ U, x ∉ C → g (j x) = j x) →
      ∃ a : S → S, Continuous a ∧ (∀ x ∈ U, a x ∈ U ∧ j (a x) = g (j x)) ∧
        ∀ x, x ∉ C → a x = x := by
    intro g hg hgC
    have hex : ∀ x, ∃ y, (x ∈ U → y ∈ U ∧ j y = g (j x)) ∧ (x ∉ C → y = x) := fun x => by
      by_cases hx : x ∈ U
      · obtain ⟨y, hy, hyx⟩ := hg x hx
        exact ⟨y, fun _ => ⟨hy, hyx⟩, fun hxC => hj.injective (hyx.trans (hgC x hx hxC))⟩
      · exact ⟨x, fun h => absurd h hx, fun _ => rfl⟩
    choose a ha haC using hex
    refine ⟨a, continuous_iff_continuousAt.2 fun x => ?_, ha, haC⟩
    by_cases hx : x ∈ C
    · rw [hj.isInducing.continuousAt_iff]
      refine (g.continuous.comp hj.continuous).continuousAt.congr ?_
      filter_upwards [hU.mem_nhds (hCU hx)] with y hy using (ha y hy).2.symm
    · refine continuousAt_id.congr ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy using (haC y hy).symm
  obtain ⟨a, hac, haU, haC⟩ := key g hg hgC
  obtain ⟨b, hbc, hbU, hbC⟩ := key g.symm hg' fun x hx hxC => by
    rw [g.symm_apply_eq, hgC x hx hxC]
  have hout : ∀ x, x ∉ U → x ∉ C := fun x hx hxC => hx (hCU hxC)
  refine ⟨⟨⟨a, b, fun x => ?_, fun x => ?_⟩, hac, hbc⟩, fun x hx => (haU x hx).2, haC⟩
  · by_cases hx : x ∈ U
    · refine hj.injective ?_
      rw [(hbU _ (haU x hx).1).2, (haU x hx).2, g.symm_apply_apply]
    · rw [haC x (hout x hx), hbC x (hout x hx)]
  · by_cases hx : x ∈ U
    · refine hj.injective ?_
      rw [(haU _ (hbU x hx).1).2, (hbU x hx).2, g.apply_symm_apply]
    · rw [hbC x (hout x hx), haC x (hout x hx)]

/-- A set of an open part is a simple diagram exactly when its image is. -/
theorem isSimpleDiagram_image_iff (hj : IsOpenEmbedding j) {M : Set X} {K : Set S} :
    IsSimpleDiagram M (j '' K) ↔ IsSimpleDiagram (j ⁻¹' M) K := by
  have h1 : ∀ p, IsCrossing M (j '' K) (j p) ↔ IsCrossing (j ⁻¹' M) K p := fun p => by
    unfold IsCrossing
    rw [hj.injective.mem_set_image]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      FurtherProofs.MullerBracelet.exists_chart_image_iff hj (q := fun z => z = 0)
  refine and_congr (FurtherProofs.MullerBracelet.isCurveDiagram_image_iff hj)
    ⟨fun h p hp => h _ ((h1 p).2 hp), fun h p hp => ?_⟩
  obtain ⟨x, -, rfl⟩ := hp.1
  exact h x ((h1 x).1 hp)

/-- A crosscut move in a disc of an open part is a crosscut move of the part. -/
theorem isCrosscutMove_preimage [T2Space S] (hj : IsOpenEmbedding j) {M B C L L' : Set X}
    (h : IsCrosscutMove M B C L L') (hB : B ⊆ range j) :
    IsCrosscutMove (j ⁻¹' M) (j ⁻¹' B) (j ⁻¹' C) (j ⁻¹' L) (j ⁻¹' L') := by
  have hne : Nonempty S := by
    obtain ⟨x, hx⟩ := SkeinAlgebra.nonempty_of_isDisk h.isDisk
    obtain ⟨y, -⟩ := hB (h.isDisk.circle_subset_disc hx)
    exact ⟨y⟩
  let f := hj.toOpenPartialHomeomorph j
  have hf : f.target = range j := by simp [f]
  have himg : ∀ {A : Set X}, A ⊆ range j → f.symm '' A = j ⁻¹' A := fun {A} hA => by
    rw [f.symm_image_eq_source_inter_preimage (hf ▸ hA)]
    simp [f]
  have hsymm : ∀ x, f.symm (j x) = x := fun x => f.left_inv (mem_univ x)
  have hc : ∀ {A : Set X}, A ⊆ range j → ContinuousOn f.symm A := fun hA =>
    f.continuousOn_symm.mono (hf ▸ hA)
  have hi : ∀ {A : Set X}, A ⊆ range j → InjOn f.symm A := fun hA =>
    f.symm.injOn.mono (hA.trans hf.ge)
  have hCB := h.isDisk.circle_subset_disc
  obtain ⟨e, he⟩ := h.chart
  obtain ⟨U, hU, hCU, hLU⟩ := h.eqOn
  obtain ⟨a, b, hab, hLC, hσ, hσ'⟩ := h.arcs
  refine ⟨?_, ⟨f.trans e, fun x hx => ?_⟩, h.disjoint.preimage j,
    ⟨j ⁻¹' U, hU.preimage hj.continuous, ?_, ?_⟩, ?_, ?_⟩
  · have h1 := h.isDisk.image_of_injOn (hc hB) (hi hB)
    rwa [himg hB, himg (hCB.trans hB)] at h1
  · simpa [f] using he hx
  · exact preimage_mono hCU
  · rw [← preimage_inter, hLU, preimage_inter]
  · have ha : a ∈ L ∩ C := hLC.ge (mem_insert a {b})
    have hb : b ∈ L ∩ C := hLC.ge (mem_insert_of_mem a rfl)
    obtain ⟨a, rfl⟩ := hB (hCB ha.2)
    obtain ⟨b, rfl⟩ := hB (hCB hb.2)
    refine ⟨a, b, fun h => hab (congrArg j h), ?_, ?_, ?_⟩
    · rw [← preimage_inter, hLC, ← image_pair, preimage_image_eq _ hj.injective]
    · have h1 := hσ.image (hc (inter_subset_right.trans hB)) (hi (inter_subset_right.trans hB))
      rwa [himg (inter_subset_right.trans hB), hsymm, hsymm] at h1
    · have h1 := hσ'.image (hc (inter_subset_right.trans hB)) (hi (inter_subset_right.trans hB))
      rwa [himg (inter_subset_right.trans hB), hsymm, hsymm] at h1
  · refine ⟨fun p hp hpM => ?_, fun p hp hpM => ?_⟩
    · obtain ⟨e, hpe, hp0, hL, hC⟩ := h.transverse.1 (j p) hp hpM
      rw [image_inter_source_eq_iff] at hL hC
      refine ⟨f.trans e, by simpa [f] using hpe, by simpa [f] using hp0, ?_, ?_⟩
      · rw [image_inter_source_eq_iff]
        exact fun x hx => hL (j x) (by simpa [f] using hx)
      · rw [image_inter_source_eq_iff]
        exact fun x hx => hC (j x) (by simpa [f] using hx)
    · obtain ⟨V, hV, hpV⟩ := h.transverse.2 (j p) hp hpM
      refine ⟨j ⁻¹' V, hj.continuous.continuousAt.preimage_mem_nhds hV, ?_⟩
      rw [← preimage_inter, ← preimage_inter, hpV, ← image_singleton,
        preimage_image_eq _ hj.injective]

end FurtherNotions.OpenSurface
