/-
The orientation of space with the first two axes exchanged.
-/
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.RibbonGraph.SpaceOrientation

/-!
# The orientation of coupons

The coupons of a ribbon graph are turned from upwards to the right, and the framing comes last.  In
space, with its axes to the right, upwards and along the framing, this is a negative basis.  So a map
of the box that gives coupons and framing the orientation opposite to that of a manifold keeps the
orientation of space.

* `FurtherTheory.GraphHQFT.preservesAt_swap_iff`: this comparison.
-/

open Module RibbonGraphB
open scoped Manifold

namespace FurtherTheory.GraphHQFT

theorem orientation_swap : ((Basis.ofEquivFun spaceCoord).reindex
    ((Equiv.swap 0 1).trans (finCongr finrank_space.symm))).orientation = -spaceOrientation := by
  rw [spaceOrientation, ← Basis.orientation_ne_iff_eq_neg, Ne, Basis.orientation_eq_iff_det_pos,
    Basis.det_reindex]
  have h := (Basis.ofEquivFun spaceCoord).det.map_swap (Basis.ofEquivFun spaceCoord)
    (i := 0) (j := 1) (by decide)
  rw [Basis.det_self] at h
  suffices ∀ v : Fin 3 → ℝ × ℝ × ℝ, v = Basis.ofEquivFun spaceCoord ∘ Equiv.swap 0 1 →
      ¬ 0 < (Basis.ofEquivFun spaceCoord).det v from this _ (by funext i; simp)
  rintro _ rfl
  rw [h]
  norm_num

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The orientation of space with the first two axes exchanged goes to the opposite orientation if
that of space is kept. -/
theorem preservesAt_swap_iff {o : Manifold.Orientation I M} {f : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ} :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) ((Basis.ofEquivFun spaceCoord).reindex
      ((Equiv.swap 0 1).trans (finCongr finrank_space.symm))).orientation).PreservesAt (-o) f p ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o f p := by
  rw [orientation_swap, ← Manifold.Orientation.neg_ofModel,
    Manifold.Orientation.preservesAt_neg_neg_iff]

end FurtherTheory.GraphHQFT
