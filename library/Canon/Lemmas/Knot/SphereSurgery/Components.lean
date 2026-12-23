/-
The components of a compact two-sided surface without edge.
-/
import Canon.Lemmas.Knot.SmoothSphere
import Canon.Lemmas.Knot.SpanningComponent
import Canon.Lemmas.Topology.BruschlinskySurgery

/-!
# The components of a compact two-sided surface without edge

Cutting a smooth sphere of `ℝ³` along a disc and pasting two discs into it gives a compact
two-sided surface without edge which is not connected.  Each of its connected components is a
compact connected two-sided surface without edge, it is the part of the whole surface in an open
set, and its group of classes of maps to the circle is a quotient of that of the whole surface.
So the components of a surface of rank zero are smooth spheres.

## Main statements

* `Knot.IsSpanning.of_connectedComponentIn_of_mem`: the component of a point in a compact
  two-sided surface without edge is such a surface, and it is the part of the surface in an open
  set.
* `Knot.IsSmoothSphere.of_connectedComponentIn`: if the group of classes of maps of the surface
  to the circle is finitely generated of rank zero, the component is a smooth sphere.
-/

open scoped Manifold ContDiff
open Set Module

namespace Knot

variable {G : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}

/-- **The component of a point in a surface without edge.**  Let `G` be a compact set that is a
smooth surface near each of its points, with a continuous field of unit normals, but not assumed
connected.  Then the connected component of a point of `G` is a compact connected two-sided
surface without edge, and it is the part of `G` in some open set. -/
theorem IsSpanning.of_connectedComponentIn_of_mem (hG : IsCompact G)
    (h1 : ∀ p ∈ G, IsSurfaceAt G p) (hν : IsUnitNormal G ν) (hx : x ∈ G) :
    IsSpanning ∅ (connectedComponentIn G x) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ connectedComponentIn G x = G ∩ U := by
  have hsub := connectedComponentIn_subset G x
  have hclosed : IsClosed (connectedComponentIn G x) := by
    rw [connectedComponentIn_eq_image hx]
    exact hG.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  refine ⟨⟨hG.of_isClosed_subset hclosed hsub, isConnected_connectedComponentIn_iff.mpr hx,
    fun p hp => (h1 p (hsub hp.1)).connectedComponentIn hp.1,
    fun p hp => absurd hp (notMem_empty p), ν, hν.mono hsub⟩, ?_⟩
  -- near each of its points the component is all of the surface
  have hloc : ∀ p ∈ connectedComponentIn G x, ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ connectedComponentIn G x ∩ U = G ∩ U := by
    intro p hp
    obtain ⟨φ, hφ, hpφ, hF⟩ := h1 p (hsub hp)
    exact exists_isOpen_connectedComponentIn_inter_eq convex_plane hpφ hp hF
  choose! U hUo hpU hUeq using hloc
  refine ⟨⋃ p ∈ connectedComponentIn G x, U p, isOpen_biUnion hUo, ?_⟩
  apply Subset.antisymm
  · intro p hp
    exact ⟨hsub hp, mem_biUnion hp (hpU p hp)⟩
  · rintro p ⟨hpG, hpU'⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hpU'
    have h3 : p ∈ G ∩ U q := ⟨hpG, hpq⟩
    rw [← hUeq q hq] at h3
    exact h3.1

/-- **The components of a surface of rank zero are smooth spheres.**  Let `G` be a compact set
that is a smooth surface near each of its points, with a continuous field of unit normals, whose
group of classes of maps to the circle is finitely generated of rank zero.  Then the connected
component of each point of `G` is a smooth sphere, and it is the part of `G` in some open
set. -/
theorem IsSmoothSphere.of_connectedComponentIn (hG : IsCompact G)
    (h1 : ∀ p ∈ G, IsSurfaceAt G p) (hν : IsUnitNormal G ν)
    [Module.Finite ℤ (Bruschlinsky.H1 ↥G)] (hrk : finrank ℤ (Bruschlinsky.H1 ↥G) = 0)
    (hx : x ∈ G) :
    IsSmoothSphere (connectedComponentIn G x) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ connectedComponentIn G x = G ∩ U := by
  obtain ⟨hS, U, hU, hGU⟩ := IsSpanning.of_connectedComponentIn_of_mem hG h1 hν hx
  obtain ⟨hfin, hle⟩ := Bruschlinsky.finite_and_finrank_le_of_isClopen_inter (X' := G)
    (C := connectedComponentIn G x) (V := connectedComponentIn G x) hU hS.isClosed hGU
    (inter_eq_self_of_subset_right (connectedComponentIn_subset G x)).symm
  exact ⟨⟨hS, hfin, Nat.eq_zero_of_le_zero (hrk ▸ hle)⟩, U, hU, hGU⟩

end Knot
