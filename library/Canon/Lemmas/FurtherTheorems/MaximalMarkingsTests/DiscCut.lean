/-
Round cuts which bound a disc.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.AddCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.PlaneDisc
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TorusCurve

/-!
# Round cuts which bound a disc

A round circle without holes inside it cuts a disc off a piece.

## Main results

* `FurtherTheorems.MaximalMarkings.IsRoundCut.isOfType_outside`: the outside has one more puncture.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar Topology
open Surface hiding Marking MarkingClass

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {V : Set S} {R : ℝ} {a : Finset ℂ} {b r : ℝ} {φ : ℂ → S} {n : ℕ}

/-- **The outside of a disc in a piece** has one more puncture than the piece. -/
theorem IsRoundCut.isOfType_outside (h : IsRoundCut R a b r) (hφ : IsPieceChart X C V R a φ)
    (hb : closedBall (b : ℂ) r ⊆ openHoledDisc R a) (hn : IsOfType (φ '' openHoledDisc R a) 0 0 n) :
    IsOfType (φ '' (openHoledDisc R a \ closedBall (b : ℂ) r)) 0 0 (n + 1) := by
  have := X.t2Space
  have hr := h.pos
  have ho := BordismPresentation.isOpen_openHoledDisc R a
  obtain ⟨δ, hδ, hs⟩ := (isCompact_closedBall (b : ℂ) r).exists_thickening_subset_open ho hb
  rw [thickening_closedBall hδ hr.le] at hs
  obtain ⟨σ, hσ, he, hσr⟩ := exists_isOpenEmbedding_ball (r := (δ + r) / r)
    ((one_lt_div hr).2 (by linarith))
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let T : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (r : ℂ) hr').trans (Homeomorph.addLeft (b : ℂ))
  have hT : ∀ z, dist (T z) b = r * ‖z‖ := fun z => by simp [T, dist_eq_norm, abs_of_pos hr]
  have hT' : ∀ z, T z ∈ closedBall (b : ℂ) r ↔ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall, hT, mem_closedBall_zero_iff, mul_le_iff_le_one_right hr]
  have hm : ∀ z, T (σ z) ∈ openHoledDisc R a := fun z => hs (by
    have := mem_ball_zero_iff.1 (hσr (mem_range_self z))
    rwa [mem_ball, hT, ← lt_div_iff₀' hr])
  let ψ : ℂ → φ '' openHoledDisc R a := fun z => ⟨φ (T (σ z)), mem_image_of_mem φ (hm z)⟩
  have hψ : IsOpenEmbedding ψ := by
    refine .of_continuous_injective_isOpenMap (.subtype_mk (hφ.1.comp_continuous
      (T.continuous.comp hσ.continuous) fun z =>
        BordismPresentation.openHoledDisc_subset R a (hm z)) _)
      (fun z w e => hσ.injective (T.injective (hφ.2.1 (hm z) (hm w) (congrArg Subtype.val e))))
      fun O hO => isOpen_induced_iff.2 ⟨φ '' (T '' (σ '' O)), isOpen_image_of_isPieceChart hφ
        (T.isOpenMap _ (hσ.isOpenMap _ hO)) ?_, ?_⟩
    · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
      exact hm z
    · ext x
      simp [ψ, Subtype.ext_iff]
  refine (isOfType_compl_disc hn hψ).of_homeomorph
    ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_))
  ext x
  constructor
  · rintro ⟨⟨_, z, hz, rfl⟩, hn, rfl⟩
    refine ⟨z, ⟨hz, fun hzb => hn ?_⟩, rfl⟩
    obtain ⟨w, rfl⟩ := T.surjective z
    have hw := (hT' w).1 hzb
    exact ⟨w, hw, Subtype.ext (congrArg (φ ∘ T) (he hw))⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨φ z, mem_image_of_mem φ hz.1⟩, ?_, rfl⟩
    rintro ⟨w, hw, e⟩
    have e := hφ.2.1 (hm w) hz.1 (congrArg Subtype.val e)
    rw [he hw] at e
    exact hz.2 (e ▸ (hT' w).2 hw)

end FurtherTheorems.MaximalMarkings
