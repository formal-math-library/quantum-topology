/-
The framings of the two tubes of the dual handles.
-/
import Canon.Lemmas.Kirby.DualHandles.Swap
import Canon.Lemmas.Kirby.ZeroTrace.Boundary

/-!
# The framings of the dual handles

A spreading self-map `Φ` of the ring and its inverse carry tubes of two knots to the lower half of
the boundary of the ring.  The manifolds glued along them are exchanged by a diffeomorphism, which
carries boundary to boundary, so the two surgered spheres are homeomorphic and the parallels of
the two tubes have linking numbers of one absolute value: if one knot has the framing zero, so
has the other.

## Main results

* `Kirby.DualHandles.RingMap.IsSpread.natAbs_sphereLinkingNumber_dual`: one absolute value.
* `Kirby.DualHandles.RingMap.IsSpread.sphereLinkingNumber_dual_eq_zero`: the framing zero passes to
  the dual knot.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.DualHandles.RingMap.IsSpread

variable {Φ : RingMap} (hΦ : Φ.IsSpread)
  {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (T : Knot.Tube K) (T' : Knot.Tube K')

include hΦ in
/-- The tubes carried to the middle circle by a spreading self-map and by its inverse have
parallels with linking numbers of one absolute value. -/
theorem natAbs_sphereLinkingNumber_dual
    (hT : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (lowPoint ((Circle.exp t : ℂ), p)))
    (hT' : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T' 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ (lowPoint ((Circle.exp t : ℂ), p))) :
    ((T.corePair 0).sphereLinkingNumber 0 1).natAbs =
      ((T'.corePair 0).sphereLinkingNumber 0 1).natAbs := by
  obtain ⟨G, -, -⟩ := hΦ.collar.exists_traceGluing T fun t p hp => (hT t p hp).symm
  obtain ⟨G', -, -⟩ := hΦ.symm.collar.exists_traceGluing T' fun t p hp => (hT' t p hp).symm
  let ψ := (G.toHomeomorph.trans hΦ.swapDiffeomorph.toHomeomorph).trans G'.toHomeomorph.symm
  refine natAbs_sphereLinkingNumber_eq ψ fun z hz => ?_
  have hb : G.toHomeomorph z ∈ (𝓡∂ 4).boundary hΦ.collar.gluing.Space :=
    G.surgeredSphere_subset_boundary ⟨z, hz, rfl⟩
  have hb' : hΦ.swapDiffeomorph (G.toHomeomorph z) ∈
      (𝓡∂ 4).boundary hΦ.symm.collar.gluing.Space := by
    rw [← hΦ.swapDiffeomorph.isLocalDiffeomorph.preimage_boundary (by simp)] at hb
    exact hb
  rw [G'.boundary_eq] at hb'
  obtain ⟨w, hw, e⟩ := hb'
  show G'.toHomeomorph.symm (hΦ.swapDiffeomorph (G.toHomeomorph z)) ∈ _
  rw [← e, Homeomorph.symm_apply_apply]
  exact hw

include hΦ in
/-- If the parallel of the tube of one knot does not link it, the same holds for the dual knot. -/
theorem sphereLinkingNumber_dual_eq_zero
    (hT : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ.invFun (lowPoint ((Circle.exp t : ℂ), p)))
    (hT' : ∀ (t : ℝ) (p : ℂ), ‖p‖ ≤ 1 →
      (T' 0 (t, p) : EuclideanSpace ℝ (Fin 4)) = Φ (lowPoint ((Circle.exp t : ℂ), p)))
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0) :
    (T'.corePair 0).sphereLinkingNumber 0 1 = 0 := by
  have h := hΦ.natAbs_sphereLinkingNumber_dual T T' hT hT'
  rwa [hlk, Int.natAbs_zero, eq_comm, Int.natAbs_eq_zero] at h

end Kirby.DualHandles.RingMap.IsSpread
