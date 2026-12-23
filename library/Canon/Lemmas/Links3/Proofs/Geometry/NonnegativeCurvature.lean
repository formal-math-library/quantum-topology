import Canon.Lemmas.Geometry.CATZero.Contractible
import Canon.Lemmas.Links.Proofs.Geometry.GeodesicSpace
import Canon.Lemmas.Links2.Metric.Geodesic
import Canon.Lemmas.Riemannian.Geometrisation.LocalModels.Basic
import Canon.Published3.Geometry.GeodesicallyConvex
import Canon.Published3.Geometry.NonnegativeCurvature

/-!
# Spaces of non-negative curvature

The local models of a collapse are metric spaces with an inequality for the squares of the
distances from a point to the points of a segment.  These are the official spaces of non-negative
curvature, which are defined by comparison triangles in the plane.  A segment of the proofs is a map
of the real line of which only the values on `[0, 1]` matter: they are those of an official geodesic
path.

## Main results

* `Published3.Links.NonnegativeCurvature.isSeg_iff`: segments.
* `Published3.Links.NonnegativeCurvature.isGeodConvex_iff`: convex sets.
* `Published3.Links.NonnegativeCurvature.isNonnegCurved_iff`: spaces of non-negative curvature.
-/

open LocalModels Set Published2.Metric

namespace Published3.Links.NonnegativeCurvature

variable {X : Type*} [MetricSpace X]

/-- **Segments.** -/
theorem isSeg_iff {c : ℝ → X} {x y : X} :
    IsSeg c x y ↔ ∃ γ : Path x y, (∀ t, γ t = c t) ∧ IsGeodesicPath γ :=
  exists_isGeodesicPath_iff.symm

/-- A geodesic path as a segment. -/
theorem isSeg_extend {x y : X} {γ : Path x y} (hγ : IsGeodesicPath γ) : IsSeg γ.extend x y :=
  isSeg_iff.2 ⟨γ, fun t => (γ.extend_extends' t).symm, hγ⟩

/-- **Convex sets.** -/
theorem isGeodConvex_iff {C : Set X} : IsGeodConvex C ↔ IsGeodesicallyConvex C := by
  refine ⟨fun h x hx y hy γ hγ t => ?_, fun h c x hx y hy hc t ht => ?_⟩
  · rw [← γ.extend_extends' t]
    exact h _ x hx y hy (isSeg_extend hγ) t t.2
  · obtain ⟨γ, hγ, hg⟩ := isSeg_iff.1 hc
    rw [← hγ ⟨t, ht⟩]
    exact h x hx y hy γ hg _

/-- The theorem of Stewart. -/
theorem sq_dist_lineMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p x y : E)
    (t : ℝ) : dist p (AffineMap.lineMap x y t) ^ 2 =
      (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, x = p - a := ⟨p - x, (sub_sub_cancel p x).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = p - b := ⟨p - y, (sub_sub_cancel p y).symm⟩
  have h : AffineMap.lineMap (p - a) (p - b) t = p - ((1 - t) • a + t • b) := by
    rw [AffineMap.lineMap_apply_module]
    module
  simp only [h, dist_eq_norm, sub_sub_cancel, sub_sub_sub_cancel_left]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm b a]
  ring

/-- **Spaces of non-negative curvature.** -/
theorem isNonnegCurved_iff : IsNonnegCurved X ↔ IsNonnegativelyCurved X := by
  have hX : Published.Geometry.IsGeodesicSpace X ↔ ∀ x y : X, ∃ c, IsSeg c x y := by
    rw [Published.Links.GeodesicSpace.isGeodesicSpace_iff]
    simp only [Metric.HasGeodesics, IsSeg, mul_comm]
  constructor
  · refine fun h => ⟨hX.2 h.exists_seg, fun p x y γ hγ p' x' y' hx hy hxy t => ?_⟩
    refine le_of_sq_le_sq ?_ dist_nonneg
    rw [sq_dist_lineMap, hx, hy, hxy, ← γ.extend_extends' t]
    exact h.comparison (isSeg_extend hγ) p t t.2
  · refine fun h => ⟨hX.1 h.1, fun {c x y} hc p t ht => ?_⟩
    obtain ⟨γ, hγ, hg⟩ := isSeg_iff.1 hc
    obtain ⟨x', y', hx, hxy, hy⟩ := EMetric.exists_euclidean_triangle
      (dist_nonneg (x := p) (y := y)) (dist_nonneg (x := p) (y := x))
      (dist_nonneg (x := x) (y := y))
      (by linarith [dist_triangle_left x y p]) (by linarith [dist_triangle p x y])
      (by linarith [dist_triangle_right p x y])
    rw [dist_comm] at hy
    rw [← hx, ← hy, ← hxy, ← sq_dist_lineMap, ← hγ ⟨t, ht⟩]
    exact pow_le_pow_left₀ dist_nonneg (h.2 p x y γ hg 0 x' y' hx hy hxy ⟨t, ht⟩) 2

end Published3.Links.NonnegativeCurvature
