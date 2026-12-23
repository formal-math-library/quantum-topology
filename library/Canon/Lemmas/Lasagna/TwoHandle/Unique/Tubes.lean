/-
The thin tubes around the cocores and their outsides.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Sheets
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch

/-!
# Tubes and their outsides

The tube `H ({‖w‖ < s} × D)` around the cocores and the outside `g (open ball) ∪ H ({s < ‖w‖})`
are open, disjoint for `s ≤ 1`, and for `r < s` the tube of radius `s` and the outside of the
radius `r` cover the interior.

## Main definitions

* `Lasagna.HandleChart.tubes`, `Lasagna.HandleChart.outsideTubes`.

## Main results

* `Lasagna.HandleChart.mem_tubes_or_mem_outsideTubes`: the cover of the interior.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T)

/-- The tubes of radius `s` around the cocores. -/
def tubes (s : ℝ) : Set W := ⋃ i, H i '' handleTube s

/-- The part of the interior outside the closed tubes of radius `s`. -/
def outsideTubes (s : ℝ) : Set W :=
  g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∪ ⋃ i, H i '' {q ∈ handleDomain | s < ‖q.1‖}

/-- A point of a chart lies in the tubes exactly when it is over their disc. -/
theorem apply_mem_tubes_iff {s : ℝ} (hs : s ≤ 1) {i : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ handleDomain) : H i q ∈ H.tubes s ↔ ‖q.1‖ < s := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, q, ⟨mem_ball_zero_iff.2 h, hq.2⟩, rfl⟩⟩
  obtain ⟨j, q', hq', he⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := H.injective' j i q' (handleTube_subset hs hq') q hq he
  exact mem_ball_zero_iff.1 hq'.1

/-- A point over the closed unit disc lies outside the tubes exactly when it is over their
outside. -/
theorem apply_mem_outsideTubes_iff {s : ℝ} {i : Fin m} {q : ℂ × ℂ} (hq : q ∈ handleDomain)
    (hq1 : ‖q.1‖ ≤ 1) : H i q ∈ H.outsideTubes s ↔ s < ‖q.1‖ := by
  refine ⟨fun h => ?_, fun h => Or.inr (mem_iUnion.2 ⟨i, q, ⟨hq, h⟩, rfl⟩)⟩
  rcases h with h | h
  · exact absurd h (H.notMem_ball' i q.1 q.2 hq1 (mem_ball_zero_iff.1 hq.2))
  obtain ⟨j, q', ⟨hq', hs⟩, he⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := H.injective' j i q' hq' q hq he
  exact hs

/-- The tubes avoid their outside. -/
theorem disjoint_tubes_outsideTubes {s : ℝ} (hs : s ≤ 1) :
    Disjoint (H.tubes s) (H.outsideTubes s) := by
  rw [disjoint_left]
  rintro x hx ho
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
  have h1 := mem_ball_zero_iff.1 hq.1
  exact lt_asymm h1 ((H.apply_mem_outsideTubes_iff (handleTube_subset hs hq)
    (h1.le.trans hs)).1 ho)

/-- The tubes are open. -/
theorem isOpen_tubes {s : ℝ} (hs : s ≤ 1) : IsOpen (H.tubes s) :=
  isOpen_iUnion fun i => H.isOpen_image i (isOpen_ball.prod isOpen_ball) (handleTube_subset hs)

/-- The tubes lie in the interior. -/
theorem isInteriorPoint_of_mem_tubes {s : ℝ} (hs : s ≤ 1) {x : W} (hx : x ∈ H.tubes s) :
    (𝓡∂ 4).IsInteriorPoint x := by
  obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
  exact H.isInteriorPoint' i q (handleTube_subset hs hq)

/-- The outside of the tubes is open. -/
theorem isOpen_outsideTubes (hm : IsHandleMaps o T g η) (s : ℝ) : IsOpen (H.outsideTubes s) :=
  (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
    hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)).union (isOpen_iUnion fun i =>
      H.isOpen_image i (isOpen_domain.inter
        (isOpen_lt continuous_const (continuous_norm.comp continuous_fst))) fun _ h => h.1)

/-- The outside of the tubes lies in the interior. -/
theorem isInteriorPoint_of_mem_outsideTubes (hm : IsHandleMaps o T g η) {s : ℝ} {x : W}
    (hx : x ∈ H.outsideTubes s) : (𝓡∂ 4).IsInteriorPoint x := by
  rcases hx with ⟨p, hp, rfl⟩ | hx
  · have hl := hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)
    refine (hl.contMDiffAt.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv ?_
      BoundarylessManifold.isInteriorPoint
    rw [← hl.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).surjective
  · obtain ⟨i, q, ⟨hq, -⟩, rfl⟩ := mem_iUnion.1 hx
    exact H.isInteriorPoint' i q hq

/-- The tubes of radius `s` and the outside of a smaller radius cover the interior. -/
theorem mem_tubes_or_mem_outsideTubes {r s : ℝ} (hrs : r < s) {x : W}
    (hx : (𝓡∂ 4).IsInteriorPoint x) : x ∈ H.tubes s ∨ x ∈ H.outsideTubes r := by
  rcases H.exists_of_isInteriorPoint' x hx with h | ⟨i, q, hq, rfl⟩
  · exact Or.inr (Or.inl h)
  rcases lt_or_ge ‖q.1‖ s with h | h
  · exact Or.inl (mem_iUnion.2 ⟨i, q, ⟨mem_ball_zero_iff.2 h, hq.2⟩, rfl⟩)
  · exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, q, ⟨hq, hrs.trans_le h⟩, rfl⟩))

end HandleChart

end Lasagna

end
