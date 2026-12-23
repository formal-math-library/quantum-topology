import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CrossingChart

/-!
# Positive maps of the plane into an oriented surface

A map of the plane into an oriented surface is positive at a point, in the sense of the proofs about
crossings, when its differential carries the two unit vectors to a positive frame.  This says that
it preserves orientation there, the plane having its standard orientation.
-/

open Module
open scoped Manifold

namespace Published3.Links

/-- The standard orientation of the plane, in which the frame `(1, 0)`, `(0, 1)` is positive. -/
noncomputable def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
    ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- **Positive maps.**  A map of the plane into a closed oriented surface is positive at a point
exactly when it preserves orientation there. -/
theorem isPositiveMapAt_iff_preservesAt {S : Canon.ClosedOrientedManifold 2}
    (f : ℝ × ℝ → S.carrier) (z : ℝ × ℝ) :
    Canon.IsPositiveMapAt f z ↔
      planeOrientation.PreservesAt (Manifold.Orientation.ofOther S.orientation) f z := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = finrank ℝ (ℝ × ℝ) := by simp
  set b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) :=
    (Basis.finTwoProd ℝ).reindex (finCongr (by simp)) with hb
  rw [Manifold.Orientation.preservesAt_iff_other]
  show _ ↔ Canon.PreservesOrientation _ b.orientation (S.orientation.orient (f z))
  rw [Canon.IsPositiveMapAt]
  induction S.orientation.orient (f z) using Module.Ray.ind with | h g hg =>
  rw [Canon.isPositiveFrame_rayOfNeZero hg, Basis.orientation,
    Canon.preservesOrientation_rayOfNeZero_iff b.det_ne_zero hg h b, b.det_self, one_mul]
  refine iff_of_eq (congrArg (fun v => 0 < g v) (funext fun i => ?_))
  obtain ⟨j, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).surjective i
  fin_cases j <;> simp [Canon.planeFrame, Canon.frameMap, hb]

end Published3.Links
