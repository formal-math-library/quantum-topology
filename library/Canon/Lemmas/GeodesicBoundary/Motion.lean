/-
Isometries of hyperbolic 3-space that preserve a closed convex region.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Geometry.Metric.HypConvex.Projection
import Canon.Lemmas.Hyperbolic.InfiniteCone.Interp

/-!
# Groups of isometries that preserve a closed convex region

Let `D` be a non-empty closed convex region of hyperbolic 3-space `H³` and `Γ` a group of isometries
that map `D` to itself.  If `Γ` acts freely and properly discontinuously on `D`, it does so on all
of `H³`: the point of `D` nearest to a fixed point is fixed too, and a closed ball lies in a closed
ball about any given point of `D`.

## Main results

* `ComparisonTheorems.GeodesicBoundary.exists_fixedPoint_mem`: an isometry that preserves `D` and has a
  fixed point has one in `D`.
* `ComparisonTheorems.GeodesicBoundary.finite_closedBall_of_orbit`: proper discontinuity from one orbit.
-/

open Set Metric
open Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary

/-- An isometry of `H³` that maps a non-empty closed convex region to itself and has a fixed point
has a fixed point in the region. -/
theorem exists_fixedPoint_mem {D : Set UpperHalfSpace} (hne : D.Nonempty) (hcl : IsClosed D)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g '' D = D) {w : UpperHalfSpace} (hw : g w = w) :
    ∃ p ∈ D, g p = p := by
  have hX : ∀ (x : UpperHalfSpace) (r : ℝ), 0 < r → HypConvex.IsHypBall x r :=
    fun x r hr => UpperHalfSpace.isHypBall x hr
  have hK : ∀ {c : ℝ → UpperHalfSpace} {p q}, HypConvex.IsSegment c p q → p ∈ D → q ∈ D →
      MapsTo c (Icc 0 1) D := fun {c p q} hc hp hq t ht => by
    refine hconv p hp q hq _ ?_
    rw [hc.dist_left ht, hc.dist_right ht]
    ring
  obtain ⟨a, ha, hfoot⟩ := HypConvex.exists_foot hX hK hne hcl w
  have hga : g a ∈ D := hg ▸ mem_image_of_mem g ha
  have h := HypConvex.cosh_mul_cosh_le_of_foot hX hK ha hfoot hga
  have he : dist w (g a) = dist w a := by
    conv_lhs => rw [← hw]
    exact g.dist_eq w a
  rw [he] at h
  have h1 : Real.cosh (dist a (g a)) ≤ 1 :=
    le_of_mul_le_mul_left (by rwa [mul_one]) (Real.cosh_pos (dist w a))
  refine ⟨a, ha, ?_⟩
  by_contra hne'
  exact h1.not_gt (Real.one_lt_cosh.2 (dist_pos.2 (Ne.symm hne')).ne')

/-- If only finitely many elements of a set `Γ` of isometries of `H³` move a point `a` by at most a
given distance, then each closed ball meets only finitely many of its images under `Γ`. -/
theorem finite_closedBall_of_orbit {Γ : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {a : UpperHalfSpace}
    (h : ∀ R : ℝ, {g | g ∈ Γ ∧ dist a (g a) ≤ R}.Finite) (c : UpperHalfSpace) (r : ℝ) :
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  refine (h (2 * (dist a c + r))).subset ?_
  rintro g ⟨hg, _, ⟨x, hx, rfl⟩, hgx⟩
  refine ⟨hg, ?_⟩
  have h1 := dist_triangle4 a c (g x) (g a)
  have h2 := dist_triangle x c a
  rw [g.dist_eq] at h1
  rw [mem_closedBall] at hx hgx
  rw [dist_comm c (g x)] at h1
  rw [dist_comm c a] at h2
  linarith

end ComparisonTheorems.GeodesicBoundary
