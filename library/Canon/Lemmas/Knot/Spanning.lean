/-
Compact connected two-sided surfaces of Euclidean three-space with a given edge, and the planes
transverse to them.
-/
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.OrientedSpan
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Knot.SurfaceVelocity
import Canon.Lemmas.Knot.TransverseLevel

/-!
# Spanning surfaces of a closed set, and regular levels

Cutting a spanning surface of a knot along a plane and pasting discs into it produces surfaces
whose edge is no longer presented as a parametrised knot: it is the image of a knot under a
diffeomorphism, or a piece of one curve joined to a piece of another.  This file states the
condition of `Knot.IsOrientedSpan` for an edge that is only a set, without naming the normal
field, and the transversality of a plane `x₀ = c` to such a surface and to its edge.

## Main definitions

* `Knot.IsSpanning C F`: the set `F` is a compact connected two-sided smooth surface of `ℝ³`
  with edge `C`.
* `Knot.IsRegularLevel C F c`: the plane `x₀ = c` is tangent neither to `F` nor to `C`.

## Main statements

* `Knot.IsOrientedSpan.isSpanning`, `Knot.IsSpanning.isOrientedSpan`: for the image of a link,
  `IsSpanning` says that some field of unit normals makes the surface a two-sided spanning
  surface of the link.
* `Knot.IsSpanning.subset`, `Knot.IsSpanning.isClosed_edge`: the edge is a closed subset of the
  surface.
* `Knot.IsSpanning.exists_isRegularLevel`: every non-empty open set of levels contains a regular
  one.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {C F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The set `F` is a compact connected two-sided smooth surface of `ℝ³` with edge `C`: `F` is
compact and connected; near each of its points off `C` it is a smooth surface without boundary
and near each point of `C` a smooth surface with boundary curve `C`; and some field of unit
normals is continuous along `F`.  No homeomorphism with a model surface is asked, and `C` is any
set. -/
structure IsSpanning (C F : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact F
  /-- The surface is connected. -/
  isConnected : IsConnected F
  /-- Off the edge the surface is smooth without boundary. -/
  interior : ∀ p ∈ F \ C, IsSurfaceAt F p
  /-- Along the edge the surface is smooth with boundary curve the edge. -/
  edge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p
  /-- The surface has a continuous field of unit normals. -/
  twoSided : ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal F ν

/-- The plane `x₀ = c` is transverse to the surface `F` and to its edge `C`: at every point of
`F` on the plane some curve of `F` starts with a velocity that leaves the plane, and at every
point of `C` on the plane some curve of `C` does. -/
def IsRegularLevel (C F : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) : Prop :=
  (∀ p ∈ F, p 0 = c → ∃ w, IsVelocityIn F p w ∧ w 0 ≠ 0) ∧
    ∀ p ∈ C, p 0 = c → ∃ w, IsVelocityIn C p w ∧ w 0 ≠ 0

/-- The edge lies in the surface. -/
theorem IsSpanning.subset (h : IsSpanning C F) : C ⊆ F :=
  fun p hp => (h.edge p hp).mem hp

/-- A spanning surface is a closed set. -/
theorem IsSpanning.isClosed (h : IsSpanning C F) : IsClosed F :=
  h.isCompact.isClosed

/-- The edge of a spanning surface is a closed set: a limit point of the edge off the edge would
have a chart in which the surface is a whole plane, also around nearby points of the edge. -/
theorem IsSpanning.isClosed_edge (h : IsSpanning C F) : IsClosed C := by
  refine isClosed_of_closure_subset fun q hq => ?_
  by_contra hqC
  have hqF : q ∈ F := closure_minimal h.subset h.isClosed hq
  obtain ⟨ψ, hψ, hqs, hψF⟩ := h.interior q ⟨hqF, hqC⟩
  obtain ⟨p, hpψ, hpC⟩ := mem_closure_iff.1 hq ψ.source ψ.open_source hqs
  exact (IsSurfaceAt.not_isSurfaceWithEdgeAt ⟨ψ, hψ, hpψ, hψF⟩ hpC) (h.edge p hpC)

section Link

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The normal field of a two-sided spanning surface of a link is a field of unit normals along
the surface. -/
theorem IsOrientedSpan.isUnitNormal (h : IsOrientedSpan L F ν) : IsUnitNormal F ν :=
  ⟨h.continuousOn, h.norm_eq_one, h.inner_eq_zero⟩

/-- A two-sided spanning surface of a link is a spanning surface of the image of the link. -/
theorem IsOrientedSpan.isSpanning (h : IsOrientedSpan L F ν) : IsSpanning L.carrier F :=
  ⟨h.isCompact, h.isConnected, h.isSurfaceAt, h.isSurfaceWithEdgeAt, ν, h.isUnitNormal⟩

/-- A spanning surface of the image of a link is a two-sided spanning surface of the link, for
each of its fields of unit normals. -/
theorem IsSpanning.isOrientedSpan (h : IsSpanning L.carrier F) (hν : IsUnitNormal F ν) :
    IsOrientedSpan L F ν :=
  ⟨h.isCompact, h.isConnected, h.interior, h.edge, hν.continuousOn, hν.norm_eq_one,
    hν.inner_eq_zero⟩

end Link

/-- Every non-empty open set of real numbers contains a level `c` such that the plane `x₀ = c`
is transverse to a given spanning surface and to its edge. -/
theorem IsSpanning.exists_isRegularLevel (h : IsSpanning C F) {s : Set ℝ} (hs : IsOpen s)
    (hne : s.Nonempty) : ∃ c ∈ s, IsRegularLevel C F c := by
  obtain ⟨c, hc, h1, h2⟩ := exists_mem_forall_exists_curve h.interior h.edge hs hne
  refine ⟨c, hc, fun p hp hpc => ?_, fun p hp hpc => ?_⟩
  · obtain ⟨γ, w, hγ, h0, hd, hw⟩ := h1 p hp hpc
    exact ⟨w, ⟨γ, h0, hγ, hd⟩, hw⟩
  · obtain ⟨γ, w, hγ, h0, hd, hw⟩ := h2 p hp hpc
    exact ⟨w, ⟨γ, h0, hγ, hd⟩, hw⟩

end Knot
