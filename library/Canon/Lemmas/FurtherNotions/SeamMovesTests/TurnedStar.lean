/-
A star in the pair of pants and its preimage under the half twist.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.OfCharts
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.StarEdges
import Canon.Lemmas.FurtherNotions.LegoGraph.InverseHalfTwist
import Canon.Lemmas.FurtherNotions.SeamMovesTests.Pants
import Canon.Lemmas.Surface.PantsType

/-!
# Stars in the pair of pants

The pair of pants has a marking by a star.  In each pair of pants of a marking the star may be
exchanged for its preimage under the half twist.

## Main results

* `FurtherNotions.SeamMoves.exists_turned_star`, `FurtherNotions.SeamMoves.exists_star`
-/

open scoped Manifold ContDiff
open Set Surface.Planar Surface.PantsModel FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- In a pair of pants the star of a marking may be exchanged for the preimage of the standard star
under the half twist. -/
theorem exists_turned_star {M : Marking X} {φ : ℂ → S} {G D : Set (Set ℂ)}
    (hG : IsStandardGraph 2 pantsHoles G D)
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) :
    ∃ M' : Marking X, M'.curves = M.curves ∧ M'.points = M.points ∧
      seamsIn M'.edges (φ '' openHoledDisc 2 pantsHoles) =
        (fun s => φ '' s) '' ((fun s => halfTwist ⁻¹' s) '' G) ∧
      seamsIn M'.distinguished (φ '' openHoledDisc 2 pantsHoles) =
        (fun s => φ '' s) '' ((fun s => halfTwist ⁻¹' s) '' D) ∧
      Marking.AgreeOutside (φ '' openHoledDisc 2 pantsHoles) M M' := by
  obtain ⟨ψ, rfl, hψ⟩ : ∃ ψ : ℂ → S, ψ ∘ halfTwist = φ ∧
      IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ :=
    ⟨φ ∘ halfTwistHomeo.symm, funext fun z => congrArg φ (halfTwistHomeo.symm_apply_apply z),
      FurtherNotions.LegoGraph.isPieceChart_comp_halfTwist_symm hφ⟩
  have hU := hψ.2.2.1
  obtain ⟨N, hc, hp, he, hd, hN⟩ := exists_exchange M hU
    (.inl ⟨2, pantsHoles, G, D, ψ, hG, hψ, rfl, rfl, rfl⟩)
  have hpre : ∀ T : Set (Set ℂ), (fun s => (ψ ∘ halfTwist) '' s) ''
      ((fun s => halfTwist ⁻¹' s) '' T) = (fun s => ψ '' s) '' T := fun T => by
    rw [image_image]
    exact image_congr fun s _ => (image_comp _ _ _).trans
      (congrArg _ (image_preimage_eq s halfTwistHomeo.surjective))
  have hsep : {c ∈ M.curves | ¬ c ⊆ ψ '' openHoledDisc 2 pantsHoles} = M.curves :=
    sep_eq_self_iff_mem_true.2 fun c hc => not_subset_piece (isCutSystem M) hU hc
  rw [image_comp, halfTwist_image_open, hpre, hpre]
  exact ⟨N, hc, hp, he, hd, agreeOutside_of_stars hU hsep (hc ▸ hsep) (by rw [hp])
    fun V hV hne => (hN V hV hne).imp Eq.symm Eq.symm⟩

/-- The pair of pants has a marking by a star. -/
theorem exists_star : ∃ (M : Marking eSurface) (G D : Set (Set ℂ)),
    IsStandardGraph 2 pantsHoles G D ∧ M.curves = ∅ ∧ M.edges = (fun s => lift '' s) '' G ∧
      M.distinguished = (fun s => lift '' s) '' D := by
  obtain ⟨G, D, hG⟩ := Marking.exists_isStandardGraph_pants
  have hφ : IsPieceChart eSurface ∅ (∅ ∪ eSurface.markedPoints) 2 pantsHoles lift := by
    simpa using isPieceChart_lift
  have hU {U : Set Pants} := isCutComponent_empty_iff (U := U) eSurface isOfType_pantsSurface
  obtain ⟨M, hc, -, h⟩ := exists_marking_of_pieceStars (X := eSurface) (C := ∅) (P := ∅)
    ⟨finite_empty, by simp, pairwise_empty _, by simp, by simp, by simp⟩
    (fun _ => (fun s => lift '' s) '' G) (fun _ => (fun s => lift '' s) '' D) fun U h =>
      .inl ⟨2, pantsHoles, G, D, lift, hG, hφ, ((hU.1 hφ.2.2.1).trans (hU.1 h).symm), rfl, rfl⟩
  obtain ⟨he, hd⟩ := h _ (hU.2 rfl)
  exact ⟨M, G, D, hG, hc, (seamsIn_interior M subset_rfl).symm.trans he,
    (seamsIn_interior M M.distinguished_subset).symm.trans hd⟩

end FurtherNotions.SeamMoves
