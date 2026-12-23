/-
Smooth spheres of Euclidean three-space, as sets.
-/
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# Smooth spheres as sets

The spheres that arise when a sphere of `ℝ³` is cut along a plane and discs are pasted in are
not given with a parametrisation by the round sphere.  This file states what is known about
them: a *smooth sphere* is a compact connected two-sided smooth surface of `ℝ³` without edge
whose group of classes of maps to the circle is finitely generated of rank zero.  The compression lemmas for spanning
surfaces (`Knot.exists_compression_of_jordan`) preserve this description.

## Main definitions

* `Knot.IsSmoothSphere S`: the set `S` is a smooth sphere of `ℝ³`.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- The set `S` is a *smooth sphere* of `ℝ³`: a compact connected two-sided smooth surface
without edge (`Knot.IsSpanning` with empty edge) whose group of classes of maps to the circle is
finitely generated of rank zero.  No parametrisation by the round sphere is part of the data. -/
structure IsSmoothSphere (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The sphere is a compact connected two-sided smooth surface without edge. -/
  isSpanning : IsSpanning ∅ S
  /-- The classes of maps of the sphere to the circle form a finitely generated group. -/
  finite : Module.Finite ℤ (Bruschlinsky.H1 ↥S)
  /-- The group of classes of maps of the sphere to the circle has rank zero. -/
  finrank_eq_zero : Module.finrank ℤ (Bruschlinsky.H1 ↥S) = 0

namespace IsSmoothSphere

variable {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A smooth sphere is compact. -/
theorem isCompact (h : IsSmoothSphere S) : IsCompact S := h.isSpanning.isCompact

/-- A smooth sphere is connected. -/
theorem isConnected (h : IsSmoothSphere S) : IsConnected S := h.isSpanning.isConnected

/-- A smooth sphere is a closed set. -/
theorem isClosed (h : IsSmoothSphere S) : IsClosed S := h.isCompact.isClosed

/-- Near each of its points a smooth sphere is a smooth surface without boundary. -/
theorem isSurfaceAt (h : IsSmoothSphere S) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) :
    IsSurfaceAt S p :=
  h.isSpanning.interior p ⟨hp, notMem_empty p⟩

/-- A smooth sphere has a continuous field of unit normals. -/
theorem exists_isUnitNormal (h : IsSmoothSphere S) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal S ν :=
  h.isSpanning.twoSided

end IsSmoothSphere

end Knot
