/-
Smooth ambient isotopies of the four-ball as motions.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.Motion

/-!
# Ambient isotopies of the ball

The maps of a smooth ambient isotopy of the ball have smooth inverses, so their differentials are
injective up to the boundary.

## Main result

* `FurtherProofs.HaydenSundberg.isClosedBallMotion_of_isBallIsotopy`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace FurtherProofs.HaydenSundberg

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The closed ball has unique derivatives. -/
theorem uniqueDiffOn_closedBall : UniqueDiffOn ℝ (closedBall (0 : E4) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩

/-- A smooth ambient isotopy of the ball is a motion of the ball. -/
theorem isClosedBallMotion_of_isBallIsotopy {ψ : ℝ → E4 → E4} (h : Knot.IsBallIsotopy ψ) :
    IsClosedBallMotion ψ := by
  have hs : ∀ t, ContDiffOn ℝ ∞ (ψ t) (closedBall 0 1) := fun t =>
    h.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => mem_prod.2 ⟨mem_univ t, hx⟩
  refine ⟨h.1, h.2.1, fun t _ => ?_, fun t _ x hx => ?_⟩
  · obtain ⟨hm, φ, -, hφ, hi⟩ := h.2.2 t
    exact BijOn.mk hm (fun x hx y hy e => by rw [← (hi x hx).1, e, (hi y hy).1])
      fun y hy => ⟨φ y, hφ hy, (hi y hy).2⟩
  · obtain ⟨hm, φ, hφs, hφ, hi⟩ := h.2.2 t
    have hd := ((hφs.differentiableOn (by simp)) _ (hm hx)).hasFDerivWithinAt.comp x
      ((hs t).differentiableOn (by simp) x hx).hasFDerivWithinAt hm
    have hid : HasFDerivWithinAt (φ ∘ ψ t) (ContinuousLinearMap.id ℝ E4) (closedBall 0 1) x :=
      (hasFDerivWithinAt_id x _).congr (fun y hy => (hi y hy).1) (hi x hx).1
    have he := (uniqueDiffOn_closedBall x hx).eq hd hid
    exact LeftInverse.injective (g := fderivWithin ℝ φ (closedBall 0 1) (ψ t x))
      fun v => DFunLike.congr_fun he v

end FurtherProofs.HaydenSundberg

end
