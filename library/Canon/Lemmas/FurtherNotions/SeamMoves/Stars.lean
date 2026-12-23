/-
The B- and S-moves between markings by stars are those of the complex of maximal markings.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.StraightStar
import Canon.Lemmas.FurtherNotions.SeamMoves

/-!
# Braiding moves and S-moves between markings by stars

The B- and S-moves of `FurtherTheorems.MaximalMarkings` draw the stars anywhere below the holes.  Up to
isotopy they are the moves of `FurtherNotions` between markings by stars.

## Main results

* `FurtherNotions.SeamMoves.exists_isBraidingMove_iff_isBMove`
* `FurtherNotions.SeamMoves.exists_isSMove_iff_star`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory FurtherTheorems.MaximalMarkings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' : Marking X}

/-- A braiding move between markings by stars is a B-move. -/
theorem isBMove_of_isBraidingMove (h : IsBraidingMove M M') : IsBMove M M' := by
  obtain ⟨hc, hp, G, D, φ, hG, h', h, ho⟩ := isBraidingMove_iff_chart.1 h
  exact ⟨φ, ⟨⟨_, hc.superset, h'.1.2.2.1⟩, ⟨_, subset_rfl, h'.1.2.2.1⟩, by rw [hc], by rw [hp], ho⟩,
    by simpa using isDrawnBelow_of_star hG h.1 h.2.1 h.2.2,
    by simpa using isDrawnBelow_of_star hG h'.1 h'.2.1 h'.2.2⟩

variable [FiniteDimensional ℝ E]

/-- **The braiding moves between markings by stars** are the B-moves, up to isotopy. -/
theorem exists_isBraidingMove_iff_isBMove :
    (∃ N N', M ≈ N ∧ M' ≈ N' ∧ IsBraidingMove N N') ↔ ∃ N N', M ≈ N ∧ M' ≈ N' ∧ IsBMove N N' := by
  refine ⟨fun ⟨N, N', hN, hN', h⟩ => ⟨N, N', hN, hN', isBMove_of_isBraidingMove h⟩, ?_⟩
  rintro ⟨N, N', hN, hN', φ, hA, hφ, hφ'⟩
  have := X.t2Space
  obtain ⟨G, D, hG⟩ := hφ.1
  have hU : φ ∘ halfTwist '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles := by
    rw [image_comp, halfTwist_image_open]
  obtain ⟨k, hk, -, hkc, hkp, hoff, hke, hkd⟩ :=
    IsDrawnBelow.exists_isotopy (by simpa using hφ) hG
  obtain ⟨l, hl, -, hlc, hlp, hoff', hle, hld⟩ :=
    IsDrawnBelow.exists_isotopy (by simpa using hφ') hG
  have hc : N.curves = N'.curves := by
    rw [← hφ.sep_curves, ← hφ'.sep_curves, hU, hA.2.2.1]
  have hp : N.points = N'.points := by
    rw [← hφ.points_sdiff, ← hφ'.points_sdiff, hU, hA.2.2.2.1]
  rw [hU] at hoff
  exact ⟨image k N, image l N', Setoid.trans hN (equiv_image_of_isIsotopy hk),
    Setoid.trans hN' (equiv_image_of_isIsotopy hl), isBraidingMove_iff_chart.2
      ⟨by rw [hkc, hlc, hc], by rw [hkp, hlp, hp], G, D, φ, hG,
        ⟨hlc ▸ hlp ▸ hφ'.isPieceChart, hle, hld⟩, ⟨hkc ▸ hkp ▸ hφ.isPieceChart, hke, hkd⟩,
        (hoff.1.trans hA.2.2.2.2.1).trans hoff'.1.symm,
        (hoff.2.trans hA.2.2.2.2.2).trans hoff'.2.symm⟩⟩

/-- **The S-moves between markings by stars** are those of the complex of maximal markings, up to
isotopy. -/
theorem exists_isSMove_iff_star [T2Space S] : (∃ N N', M ≈ N ∧ M' ≈ N' ∧ FurtherNotions.IsSMove N N') ↔
    ∃ N N', M ≈ N ∧ M' ≈ N' ∧ FurtherTheorems.MaximalMarkings.IsSMove N N' := by
  constructor <;> rintro ⟨N, N', hN, hN', h⟩
  · obtain ⟨c, hc, G, D, φ, hG, h, hl⟩ := h
    exact ⟨N, N', hN, hN', c, hc, φ, by simpa using isDrawnBelow_of_star hG h.1 h.2.1 h.2.2, hl⟩
  · obtain ⟨c, hc, φ, hφ, hl, hr, s, t, hs, ht, h⟩ := h
    obtain ⟨G, D, hG⟩ := hφ.1
    obtain ⟨k, hk, -, hkc, hkp, -, hke, hkd⟩ :=
      IsDrawnBelow.exists_isotopy (by simpa using hφ) hG
    obtain rfl : N' = image (s * t * s)⁻¹ N := eq_image _ h.symm
    exact ⟨image k N, image (s * t * s)⁻¹ (image k N),
      Setoid.trans hN (equiv_image_of_isIsotopy hk),
      Setoid.trans hN' (equiv_image _ (equiv_image_of_isIsotopy hk)), c, hkc ▸ hc, G, D, φ, hG,
      ⟨hkc ▸ hkp ▸ hφ.isPieceChart, hke, hkd⟩, hl, hr, s, t, hs, ht,
      inv_inv (s * t * s) ▸ (isImage_image (s * t * s)⁻¹ (image k N)).symm⟩

end FurtherNotions.SeamMoves
