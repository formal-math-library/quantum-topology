/-
A round circle in a chart of a piece may be removed from the cuts.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Moves

/-!
# Removal of a round circle

A round circle around the last holes in a chart of a piece may be added to the cuts of a maximal
marking.  An F-move removes it again.

## Main result

* `FurtherTheorems.MaximalMarkings.IsRoundCut.exists_circleRemoval`: markings with and without it.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C : Set (Set S)} {P : Set S} {R b r : ℝ} {a : Finset ℂ} {φ : ℂ → S}

/-- A disc with holes on the real axis has a standard graph. -/
theorem exists_isStandardGraph (hR : 1 / 2 < R) (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) : ∃ G D, IsStandardGraph R a G D := by
  obtain ⟨t, ht, htR⟩ := exists_between hR
  refine ⟨_, _, ha, hd, -t * Complex.I, ?_, ?_, rfl, rfl⟩
  · simpa [abs_of_pos (show 0 < t by linarith)]
  · simp
    linarith

/-- A circle which keeps its distance from the other circles, by the positions of the centres. -/
theorem isRoundCut_of_norm (ha : ∀ z ∈ a, z.im = 0 ∧ ‖z‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) (hr : 0 < r) (hR : |b| + r < R)
    (hb : ∀ w ∈ a, w = b ∧ 1 / 2 < r ∨ r + 1 / 2 < ‖w - b‖) : IsRoundCut R a b r := by
  refine ⟨ha, hd, hr, fun z hz => mem_openHoledDisc_iff.2 ⟨?_, fun w hw => ?_⟩⟩
  · have := norm_le_norm_add_norm_sub' z b
    rw [mem_sphere_iff_norm.1 hz, Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  · rcases hb w hw with ⟨rfl, h⟩ | h
    · rwa [mem_sphere_iff_norm.1 hz]
    · have := norm_sub_le_norm_sub_add_norm_sub w z b
      rw [norm_sub_rev w z, mem_sphere_iff_norm.1 hz] at this
      linarith

/-- **A round circle around the last holes in a chart of a piece may be removed from the cuts.** -/
theorem IsRoundCut.exists_circleRemoval (h : IsRoundCut R a b r) (hC : IsCutSystem I C P)
    (hφ : IsPieceChart X C (P ∪ X.markedPoints) R a φ) (hR : 1 / 2 < R) (ha : a.card ≤ 2)
    (h₁ : (innerHoles a b r).card ≤ 2) (h₂ : (outerHoles a b r).card ≤ 2)
    (hab : ∀ z ∈ a, z.re < b + r)
    (hstar : ∀ U, IsCutComponent I C U → U ≠ φ '' openHoledDisc R a → ∃ G D, IsStar X C P U G D) :
    ∃ M N : Marking X, IsMaximal M ∧ IsMaximal N ∧ N.curves = C ∧ N.points = P ∧
      M.curves = insert (φ '' sphere b r) C ∧ M.points = insert (φ (b - r * Complex.I)) P ∧
      IsFMove M N := by
  classical
  choose! G D hG using hstar
  obtain ⟨G₀, D₀, hG₀⟩ := exists_isStandardGraph hR h.hole h.disjoint
  set W := φ '' openHoledDisc R a with hW
  obtain ⟨N, hN, hNc, hNp, hNs⟩ := MaximalMarkings.exists_marking (X := X) hC
    (fun U => if U = W then (fun s => φ '' s) '' G₀ else G U)
    (fun U => if U = W then (fun s => φ '' s) '' D₀ else D U) fun U hU => by
      by_cases h : U = W
      · simp only [h, if_true]
        exact Or.inl ⟨R, a, G₀, D₀, φ, ha, hG₀, hφ, rfl, rfl, rfl⟩
      · simpa only [h, if_false] using hG U hU h
  have hNW := hNs W hφ.2.2.1
  rw [if_pos rfl, if_pos rfl] at hNW
  obtain ⟨M, hM, hMc, hMp, -, hMN⟩ := h.exists_isFMove h₁ h₂ hab hN
    (isDrawnBelow_of_star hG₀ (by rwa [hNc, hNp]) hNW.1 hNW.2)
  exact ⟨M, N, hM, hN, hNc, hNp, hNc ▸ hMc, hNp ▸ hMp, hMN⟩

end FurtherTheorems.MaximalMarkings
