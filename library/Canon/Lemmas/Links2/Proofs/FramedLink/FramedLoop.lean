/-
Framed loops in the proofs about band sums.
-/
import Canon.Lemmas.Links2.Proofs.Skein.FramedLoop
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandLinking

/-!
# Framed loops and framed knots

The proofs about linking numbers of band sums use framed loops `Canon.IsFramedLoop`: a smooth closed
curve of period `1` in three-space without double points, and a vector field along it that is
nowhere tangent.  They are the official framed knots, which have the period `2π`.

## Main statement

* `Published2.Links.FramedLoop.isFramedLoop_iff_framedLink`
-/

open scoped Real

namespace Published2.Links.FramedLoop

/-- A curve in three-space and a vector field along it are a framed loop of the proofs about band
sums exactly when they are an official framed knot with its framing, read in the time `2π t`. -/
theorem isFramedLoop_iff_framedLink {γ u : ℝ → EuclideanSpace ℝ (Fin 3)} :
    Canon.IsFramedLoop γ u ↔
      ∃ L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ t, γ t = L.toFun 0 (2 * π * t) ∧ u t = L.framing 0 (2 * π * t) := by
  rw [← isFramedLoop_iff]
  constructor
  · intro h
    exact ⟨h.smooth, h.isFraming.smooth, h.simple.periodic, h.isFraming.periodic, h.simple.eq_imp,
      fun t => linearIndependent_pair_iff.2 ⟨h.deriv_ne_zero t, h.isFraming.ne_smul_deriv t⟩⟩
  · intro h
    have hi := fun t => linearIndependent_pair_iff.1 (h.independent t)
    exact ⟨⟨h.contDiff.continuous, h.periodic, h.inj⟩, h.contDiff, fun t => (hi t).1,
      ⟨h.contDiff_frame, h.periodic_frame, fun t => (hi t).2⟩⟩

end Published2.Links.FramedLoop
