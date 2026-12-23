/-
The limit tuples of twisted curves on the closed strip off the exceptional points.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitEdge

/-!
# Distinct points on the closed strip

Off the exceptional points the limit of tautological maps of twisted curves consists of distinct
points, on both edges of the strip as inside.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.nodup_closedStrip`: the points are distinct off `B`.
-/

open scoped Manifold
open Set HeegaardFloer Metric

noncomputable section

namespace BorderedFloer.Isotopy.IsLimitMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {M : ℕ} {V : Set H.Surface}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **Off the exceptional points the points of the limit are distinct**, on the edges as
inside. -/
theorem nodup_closedStrip (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (hzB : z ∉ B) :
    (SymmetricProductSpace.points (W (z.re, z.im))).Nodup := by
  rcases hz.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact h.nodup_beta z.im
  rcases hz.2.eq_or_lt with h1 | h1
  · rw [h1]
    refine (h.nodup_edge hJ hV hpV ?_).2
    rwa [show ((1 : ℂ) + z.im * Complex.I) = z from Complex.ext (by simp [h1]) (by simp)]
  · exact h.nodup hJ ⟨h0, h1⟩ hzB

end BorderedFloer.Isotopy.IsLimitMap

end
