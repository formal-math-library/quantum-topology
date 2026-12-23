import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Manifold3.OrientedSurgery

/-!
# The alternating sum of an algebraically split unit-framed link

Surgery along a framing `ε = ± 1` is surgery with coefficient `ε` along the zero-framed tube
obtained by twisting the given one `-ε` times.  On an algebraically split link of the 3-sphere
this gives an integral homology sphere, and so does every sublink; so the link has an alternating
sum.

## Main results

* `FurtherProofs.DInvariant.Manifold3.IsOrientedDehnSurgery.twist`: twisting the tube shifts the
  coefficients. -/

open scoped Manifold ContDiff

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

/-- Surgery with coefficients `(p + k q) / q` along a tube is surgery with coefficients `p / q`
along the tube twisted `k` times. -/
theorem IsOrientedDehnSurgery.twist {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {k p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery oY T (fun i => p i + k i * q i) q oM) :
    IsOrientedDehnSurgery oY (T.twist k) p q oM := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, hor, hgs, hgo, hcov, hdet, hglue⟩ := h
  refine ⟨hM, fun i => Knot.Tube.twist_preserves k (hT i), e, g, fun i => r i - k i * s i, s,
    he, hes, hor, hgs, hgo, hcov, fun i => ?_,
    (SurgeryData.glue_twist_iff T k p q (fun i => r i - k i * s i) s).2 ?_⟩
  · have := hdet i
    simp only at this ⊢
    linarith
  · simpa using hglue

end FurtherProofs.DInvariant.Manifold3

end
