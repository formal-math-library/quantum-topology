import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Intersections, products and level sets of compact polyhedra

A bounded set is a compact polyhedron exactly when it is a union of closed cells of finitely many
affine functions.  So intersections and products of compact polyhedra are compact polyhedra, and so
are the parts of them where a piecewise-affine function is not positive.

## Main results

* `PLTopology.isCompactPolyhedron_inter`, `PLTopology.isCompactPolyhedron_prod`.
* `PLTopology.isCompactPolyhedron_sublevel`, `PLTopology.isCompactPolyhedron_level`.
* `PLTopology.exists_isCompactPolyhedron_nhds`: small neighbourhoods which are compact polyhedra.
-/

open Set Topology Canon Canon.GluingSpines Geometry.SimplicialComplex

namespace PLTopology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A bounded union of closed cells of finitely many affine functions is a compact polyhedron. -/
theorem isCompactPolyhedron_of_isSignClosed {L : Finset (E →ᴬ[ℝ] ℝ)} {X : Set E}
    (h : IsSignClosed L X) (hX : Bornology.IsBounded X) : IsCompactPolyhedron X :=
  ⟨signComplex L X, finite_faces_signComplex _ _, h.space_signComplex hX⟩

variable [FiniteDimensional ℝ E]

/-- A compact polyhedron is a union of closed cells of finitely many affine functions. -/
theorem exists_isSignClosed {X : Set E} (hX : IsCompactPolyhedron X) :
    ∃ L : Finset (E →ᴬ[ℝ] ℝ), IsSignClosed L X := by
  obtain ⟨K, hK, rfl⟩ := hX
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hK
  exact ⟨L, IsSignClosed.biUnion hL⟩

/-- The intersection of two compact polyhedra is a compact polyhedron. -/
theorem isCompactPolyhedron_inter {X Y : Set E} (hX : IsCompactPolyhedron X)
    (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ∩ Y) := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed hX
  obtain ⟨M, hM⟩ := exists_isSignClosed hY
  exact isCompactPolyhedron_of_isSignClosed
    ((hL.mono Finset.subset_union_left).inter (hM.mono Finset.subset_union_right))
    ((isCompact_of_isCompactPolyhedron hX).isBounded.subset inter_subset_left)

/-- The part of a compact polyhedron where a piecewise-affine function is not positive is a compact
polyhedron. -/
theorem isCompactPolyhedron_sublevel {X : Set E} (hX : IsCompactPolyhedron X) {f : E → ℝ}
    (hf : IsPiecewiseAffineOn f X) : IsCompactPolyhedron {x ∈ X | f x ≤ 0} := by
  classical
  obtain ⟨K, hK, rfl⟩ := hX
  obtain ⟨K', hK', hsub, haff⟩ := exists_subdivision_affineOn hK hf
  choose! g hg using haff
  have h : {x ∈ K.space | f x ≤ 0} =
      ⋃ s : K'.faces, convexHull ℝ (s : Set E) ∩ halfSpaceInter {-g s} := by
    ext x
    simp only [← hsub.space_eq, mem_space_iff, mem_ofPred_eq, mem_iUnion, halfSpaceInter,
      Finset.mem_singleton, forall_eq, mem_inter_iff, Subtype.exists]
    constructor
    · rintro ⟨⟨s, hs, hx⟩, hfx⟩
      exact ⟨s, hs, hx, by simpa [← hg s hs hx] using hfx⟩
    · rintro ⟨s, hs, hx, hgx⟩
      exact ⟨⟨s, hs, hx⟩, by simpa [hg s hs hx] using hgx⟩
  have := hK'.to_subtype
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hK'
  rw [h]
  exact isCompactPolyhedron_iUnion fun s ↦ isCompactPolyhedron_of_isSignClosed
    (((hL s s.2).mono Finset.subset_union_left).inter
      (isSignClosed_halfSpaceInter (L := L ∪ {-g s}) Finset.subset_union_right))
    ((s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded.subset inter_subset_left)

/-- The part of a compact polyhedron where a piecewise-affine function vanishes is a compact
polyhedron. -/
theorem isCompactPolyhedron_level {X : Set E} (hX : IsCompactPolyhedron X) {f : E → ℝ}
    (hf : IsPiecewiseAffineOn f X) : IsCompactPolyhedron {x ∈ X | f x = 0} := by
  have hneg : IsPiecewiseAffineOn (-f) X :=
    (isPiecewiseAffineOn_continuousAffineMap (-ContinuousAffineMap.id ℝ ℝ) univ).comp hf
      (mapsTo_univ _ _)
  have h : {x ∈ X | f x = 0} = {x ∈ X | f x ≤ 0} ∩ {x ∈ X | (-f) x ≤ 0} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, Pi.neg_apply, Left.neg_nonpos_iff]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩, fun h ↦ ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩⟩
  exact h ▸ isCompactPolyhedron_inter (isCompactPolyhedron_sublevel hX hf)
    (isCompactPolyhedron_sublevel hX hneg)

/-- The product of two compact polyhedra is a compact polyhedron. -/
theorem isCompactPolyhedron_prod [FiniteDimensional ℝ F] {X : Set E} {Y : Set F}
    (hX : IsCompactPolyhedron X) (hY : IsCompactPolyhedron Y) : IsCompactPolyhedron (X ×ˢ Y) := by
  obtain ⟨K, hK, rfl⟩ := hX
  obtain ⟨L, hL, rfl⟩ := hY
  have := hK.to_subtype
  have := hL.to_subtype
  have h : K.space ×ˢ L.space = ⋃ p : K.faces × L.faces,
      convexHull ℝ ((p.1 : Set E) ×ˢ (p.2 : Set F)) := by
    ext ⟨x, y⟩
    simp [convexHull_prod, mem_space_iff]
  exact h ▸ isCompactPolyhedron_iUnion fun p ↦
    isCompactPolyhedron_convexHull (p.1.1.finite_toSet.prod p.2.1.finite_toSet)

/-- Every point has small neighbourhoods which are compact polyhedra. -/
theorem exists_isCompactPolyhedron_nhds {x : E} {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ C ∈ 𝓝 x, C ⊆ U ∧ IsCompactPolyhedron C := by
  obtain ⟨b, hb, hbU⟩ := exists_mem_interior_convexHull_affineBasis hU
  exact ⟨_, mem_interior_iff_mem_nhds.1 hb, hbU, isCompactPolyhedron_convexHull (finite_range b)⟩

end PLTopology
