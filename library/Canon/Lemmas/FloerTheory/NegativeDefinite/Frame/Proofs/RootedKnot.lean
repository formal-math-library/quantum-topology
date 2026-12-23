/-
The knot whose first two surgeries are the ends of a bordism of one two-handle.
-/
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Reroot
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# The rooted knot of a bordism of one two-handle

A bordism of one two-handle between connected ends is surgery along a framed knot.  Seen from
the surgery with coefficient one more, its two ends are the surgeries with coefficients zero and
one of one knot in a connected closed manifold, in this order, as the frame of the surgery
triangle takes them.

## Main results

* `FloerTheory.NegativeDefinite.exists_rootedKnot_of_hasTwoHandles`: the manifold and the knot.
-/

open scoped Manifold ContDiff
open FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **The rooted knot.**  The ends of a bordism of one two-handle between connected manifolds are
the surgeries with coefficients `0 / 1` and `1 / 1`, in this order, along a positively oriented
tube of a knot in a connected closed oriented manifold. -/
theorem exists_rootedKnot_of_hasTwoHandles {M N : BordismB.ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] [ConnectedSpace N.carrier] (W : BordismB M N)
    (h : HasTwoHandles W 1) :
    ∃ (Y : BordismB.ClosedOrientedManifold 3) (_ : ConnectedSpace Y.carrier)
      (K : Knot.Link (𝓡 3) Y.carrier 1) (T : Knot.Tube K), T.PreservesOrientation Y.orientation ∧
      Manifold3.IsOrientedDehnSurgery Y.orientation T (fun _ => 0) (fun _ => 1) M.orientation ∧
      Manifold3.IsOrientedDehnSurgery Y.orientation T (fun _ => 1) (fun _ => 1) N.orientation := by
  obtain ⟨K, T, hT, h₀, -⟩ := exists_trace_of_hasTwoHandles W h
  obtain ⟨Y, h₁⟩ := Manifold3.exists_closed_isOrientedDehnSurgery M T hT
    (p := fun _ => 1) (q := fun _ => 1) fun _ => isCoprime_one_left
  obtain ⟨K', T', hT', hM, hN⟩ := exists_rerootedTube h₀ h₁
  have : PreconnectedSpace Y.carrier :=
    (Clasper.preconnectedSpace_iff_of_isOrientedDehnSurgery hM).2 inferInstance
  exact ⟨Y, { toNonempty := ⟨K' 0 0⟩ }, K', T', hT', hM, hN⟩

end FloerTheory.NegativeDefinite

end
