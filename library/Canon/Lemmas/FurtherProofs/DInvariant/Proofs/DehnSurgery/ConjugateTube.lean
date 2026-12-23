import Canon.Lemmas.Knot.OrientedLongitude

/-!
# Dehn surgery and conjugated tubes

A Dehn surgery is measured in a tube through its exterior, its boundary tori and the curves of
the slopes on them.  The tube conjugated on some components keeps these for the slope `0/1`.
-/

open scoped Manifold ContDiff

open Metric Set

noncomputable section

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The tube conjugated on some components has the same open tubular neighbourhood. -/
theorem openTube_conjOn (T : Tube L) (c : Fin n → Bool) :
    (T.conjOn c).openTube = T.openTube :=
  iUnion_congr fun i => T.conjOn_image c i fun w w' h hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [← h]

end FurtherProofs.DInvariant.Knot.Tube
