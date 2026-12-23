/-
An A-move is a path of F-moves through the marking without the exchanged cuts.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.BelowCut
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnMove

/-!
# A-moves and F-moves

An A-move exchanges two cuts of a sphere with four holes.  The marking without cuts of this sphere
is obtained from both ends of the move by an F-move, after a choice of the distinguished edges.

## Main results

* `FurtherTheorems.MaximalMarkings.IsAMove.exists_isDrawnCut`: the marking without the two cuts.
* `FurtherTheorems.MaximalMarkings.IsAMove.exists_isFMove`: the two F-moves.
* `FurtherTheorems.MaximalMarkings.IsAMove.exists_mem_subdivisions`: the ends as subdivisions.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X}

/-- **The marking without the two cuts** which an A-move exchanges. -/
theorem IsAMove.exists_isDrawnCut (h : IsAMove M M') : ∃ (L : Marking X) (φ : ℂ → S),
    IsDrawnCut 4 {-2, 0, 2} φ (-1) 2 M L ∧ IsDrawnCut 4 {-2, 0, 2} φ 1 2 M' L := by
  obtain ⟨φ, hA, hM, hM'⟩ := h
  have hw : (7 / 2 : ℂ) ∈ openHoledDisc 4 {-2, 0, 2} := by
    refine mem_openHoledDisc_iff.2 ⟨by norm_num, ?_⟩
    simp
    norm_num
  have hp := hM.mem_points (by simp [sub_eq_add_neg, add_comm]) hw
    (by rw [mem_sphere, dist_eq_norm]; norm_num)
  have hp' := hM'.mem_points (by simp) hw (by rw [mem_sphere, dist_eq_norm]; norm_num)
  rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp] at hM
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp] at hM'
  obtain ⟨L, hML, hL⟩ := hM.exists_without
  refine ⟨L, φ, hM.isDrawnCut hML hL (by simpa using hp), hM'.isDrawnCut ⟨hA.2.1, hML.2.1,
    hA.2.2.1.symm.trans hML.2.2.1, hA.2.2.2.1.symm.trans hML.2.2.2.1,
    hA.2.2.2.2.1.symm.trans hML.2.2.2.2.1, hA.2.2.2.2.2.symm.trans hML.2.2.2.2.2⟩ hL
    (by simpa using hp')⟩

/-- The marking without the two cuts has the common cuts. -/
theorem IsDrawnCut.curves_inter {L : Marking X} {φ : ℂ → S}
    (h : IsDrawnCut 4 {-2, 0, 2} φ (-1) 2 M L) (h' : IsDrawnCut 4 {-2, 0, 2} φ 1 2 M' L) :
    L.curves = M.curves ∩ M'.curves := by
  rw [h.curves, h'.curves]
  refine subset_antisymm (fun c hc => ⟨.inr hc, .inr hc⟩) fun c hc => ?_
  rcases hc with ⟨rfl | hc, e | hc'⟩
  · have h₃ : (-3 : ℂ) ∈ sphere ((-1 : ℝ) : ℂ) 2 := by
      rw [mem_sphere, dist_eq_norm]
      norm_num
    obtain ⟨w, hw, e⟩ := e.subset (mem_image_of_mem φ h₃)
    rw [h.isLowerChart.isPieceChart.2.1 (h'.isRoundCut.subset hw) (h.isRoundCut.subset h₃) e,
      mem_sphere, dist_eq_norm] at hw
    norm_num at hw
  exacts [hc', hc, hc]

/-- **An A-move is a path of two F-moves**, one of them backwards, up to isotopy and the choice of
the distinguished edges. -/
theorem IsAMove.exists_isFMove [FiniteDimensional ℝ E] (h : IsAMove M M') :
    ∃ L : Marking X, L.curves = M.curves ∩ M'.curves ∧
      (∃ N K, IsSame M N ∧ IsFMove N K ∧ IsSame K L) ∧
        ∃ N K, IsSame M' N ∧ IsFMove N K ∧ IsSame K L := by
  obtain ⟨L, φ, hL, hL'⟩ := h.exists_isDrawnCut
  exact ⟨L, hL.curves_inter hL', hL.exists_isFMove, hL'.exists_isFMove⟩

/-- **The ends of an A-move are subdivisions** of the marking without the two cuts. -/
theorem IsAMove.exists_mem_subdivisions [FiniteDimensional ℝ E] (h : IsAMove M M')
    {a b : MaximalMarkingClass X} (ha : a.toMarkingClass = ⟦M⟧) (hb : b.toMarkingClass = ⟦M'⟧) :
    ∃ L : Marking X, L.curves = M.curves ∩ M'.curves ∧ a ∈ subdivisions ⟦L⟧ ∧
      b ∈ subdivisions ⟦L⟧ := by
  obtain ⟨L, hL, ⟨N, K, h₁, h₂, h₃⟩, N', K', h₁', h₂', h₃'⟩ := h.exists_isFMove
  refine ⟨L, hL, show Subdivides a.toMarkingClass ⟦L⟧ from ?_,
    show Subdivides b.toMarkingClass ⟦L⟧ from ?_⟩
  · exact ha ▸ (h₁.subdivides.tail ⟨N, K, .inl h₂, rfl, rfl⟩).trans h₃.subdivides
  · exact hb ▸ (h₁'.subdivides.tail ⟨N', K', .inl h₂', rfl, rfl⟩).trans h₃'.subdivides

end FurtherTheorems.MaximalMarkings
