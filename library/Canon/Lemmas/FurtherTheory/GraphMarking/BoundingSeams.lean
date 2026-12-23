/-
Markings by seams which bound discs are the standard markings.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Seams
import Canon.Lemmas.FurtherTheory.PantsTriangle.Bounding
import Canon.Lemmas.FurtherTheory.PantsTriangle.Straight
import Canon.Lemmas.Surface.ContractibleCurveDisc

/-!
# Seams which bound discs

The seams in a pair of pants are the standard ones in some chart exactly when they bound a disc in
it.  So the markings by straight triangles are the pants decompositions with seams for which the
three seams of each pair of pants bound a disc.

## Main results

* `FurtherTheory.Marking.isStandard_iff_boundsDisk`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory

/-- No hole lies inside a curve that bounds a disc in the pair of pants. -/
theorem PantsTriangle.notMem_inside_of_boundsDisk {C : Set ℂ} (hC : C ⊆ holedDisc 2 pantsHoles)
    (h : BoundsDisk (Subtype.val ⁻¹' C : Set (holedDisc 2 pantsHoles))) {z : ℂ}
    (hz : z ∈ pantsHoles) : z ∉ Jordan.inside C := by
  intro hi
  have hne : ∀ w : holedDisc 2 pantsHoles, (w : ℂ) - z ≠ 0 := fun w hw =>
    w.2.2 (mem_biUnion hz (sub_eq_zero.1 hw ▸ mem_ball_self one_half_pos))
  let f : holedDisc 2 pantsHoles → {w : ℂ // w ≠ 0} := fun w => ⟨w - z, hne w⟩
  have hf : Topology.IsEmbedding f := .of_comp (by fun_prop) continuous_subtype_val
    ((Homeomorph.subRight z).isEmbedding.comp .subtypeVal)
  refine (h.image hf).zero_notMem_inside ?_
  have hC' : Subtype.val '' (f '' (Subtype.val ⁻¹' C)) = Homeomorph.subRight z '' C := by
    conv_rhs => rw [← inter_eq_right.2 hC, ← Subtype.image_preimage_coe]
    simp only [f, image_image, Homeomorph.subRight_apply]
  rw [hC', Jordan.inside_image]
  exact ⟨z, hi, sub_self z⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- **A pants decomposition with seams is standard exactly when its seams bound discs**: in a chart
of each pair of pants, the union of its three seams bounds a disc. -/
theorem Marking.isStandard_iff_boundsDisk (M : Surface.Marking X) : M.IsStandard ↔
    ∀ x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ, ∃ (φ : ℂ → S) (T : Set (Set ℂ)),
      IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ ∧
        x ∈ φ '' openHoledDisc 2 pantsHoles ∧ IsPantsSeams T ∧
        seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) = (fun s => φ '' s) '' T ∧
        BoundsDisk (Subtype.val ⁻¹' ⋃₀ T : Set (holedDisc 2 pantsHoles)) := by
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨φ, ⟨hφ, hs⟩, hx⟩
    exact ⟨φ, standardSeams, hφ, hx, isPantsSeams_standardSeams, hs,
      PantsTriangle.boundsDisk_standardSeams⟩
  · rintro ⟨φ, T, hφ, hx, hT, hs, hd⟩
    have hin : ∀ {T : Set (Set ℂ)}, IsPantsSeams T →
        BoundsDisk (Subtype.val ⁻¹' ⋃₀ T : Set (holedDisc 2 pantsHoles)) →
        ∀ z ∈ pantsHoles, z ∉ Jordan.inside (⋃₀ T) := fun hT hd _ =>
      PantsTriangle.notMem_inside_of_boundsDisk (sUnion_subset fun A hA =>
        (BordismPresentation.Markings.isPantsSeams_subset hT hA).1.trans <| union_subset
          (BordismPresentation.openHoledDisc_subset _ _) fun z hz =>
            PantsModel.carrier_eq.subset (PantsModel.vertices_subset hz).1) hd
    obtain ⟨g, -, hg, hgT⟩ := PantsTriangle.exists_isModelMap isPantsSeams_standardSeams hT
      (hin isPantsSeams_standardSeams PantsTriangle.boundsDisk_standardSeams) (hin hT hd)
    obtain ⟨hφg, he⟩ := hg.isPieceChart hφ
    refine ⟨φ ∘ g, ⟨hφg, ?_⟩, he ▸ hx⟩
    rw [he, hs, ← hgT, image_image]
    simp only [image_comp]

end FurtherTheory
