/-
The component of a connected edge in a compact two-sided surface, in set form.
-/
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.Spanning

/-!
# The component of the edge in a compact two-sided surface

Cutting a spanning surface along a disc and pasting two discs into it gives a compact two-sided
surface with the same edge which need not be connected.  If the edge is connected, the connected
component that contains it is a spanning surface, and it is a relatively open part of the whole
surface: a surface is locally connected, since near each of its points it is the image under a
chart of a convex piece of a plane or of a half-plane.

## Main statements

* `Knot.IsSpanning.of_connectedComponentIn`: the component of the connected edge `C` in a compact
  two-sided surface `G` with edge `C` is a spanning surface with edge `C`, and it is the part of
  `G` in some open set.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- **The component of the edge.**  Let `G` be a compact set that is a smooth surface near its
points off `C` and a smooth surface with boundary curve `C` along `C`, with a continuous field of
unit normals, but not assumed connected, and let `C` be connected.  Then the connected component
of `G` that contains `C` is a spanning surface with edge `C`, and it is the part of `G` in some
open set. -/
theorem IsSpanning.of_connectedComponentIn {C G : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hG : IsCompact G)
    (h1 : ∀ p ∈ G \ C, IsSurfaceAt G p) (h2 : ∀ p ∈ C, IsSurfaceWithEdgeAt G C p)
    (hν : IsUnitNormal G ν) (hC : IsConnected C) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ C) :
    IsSpanning C (connectedComponentIn G x) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ connectedComponentIn G x = G ∩ U := by
  have hCG : C ⊆ G := fun p hp => (h2 p hp).mem hp
  have hxG : x ∈ G := hCG hx
  have hCcomp : C ⊆ connectedComponentIn G x :=
    hC.isPreconnected.subset_connectedComponentIn hx hCG
  have hsub := connectedComponentIn_subset G x
  have hclosed : IsClosed (connectedComponentIn G x) := by
    rw [connectedComponentIn_eq_image hxG]
    exact hG.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  refine ⟨⟨hG.of_isClosed_subset hclosed hsub, isConnected_connectedComponentIn_iff.mpr hxG,
    fun p hp => (h1 p ⟨hsub hp.1, hp.2⟩).connectedComponentIn hp.1,
    fun p hp => (h2 p hp).connectedComponentIn (hCcomp hp), ν, hν.mono hsub⟩, ?_⟩
  -- near each of its points the component is all of the surface
  have hloc : ∀ p ∈ connectedComponentIn G x, ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ connectedComponentIn G x ∩ U = G ∩ U := by
    intro p hp
    by_cases hpC : p ∈ C
    · obtain ⟨φ, hφ, hpφ, hF, -⟩ := h2 p hpC
      exact exists_isOpen_connectedComponentIn_inter_eq convex_halfPlane hpφ hp hF
    · obtain ⟨φ, hφ, hpφ, hF⟩ := h1 p ⟨hsub hp, hpC⟩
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

end Knot
