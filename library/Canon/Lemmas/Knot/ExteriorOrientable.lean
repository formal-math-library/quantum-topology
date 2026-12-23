/-
The exterior of a knot in the 3-sphere is a compact orientable manifold bounded by one torus.
-/
import Canon.Knot.CompactComplement
import Canon.Lemmas.Knot.ExteriorChart
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.TopManifold.EuclideanEmbedding

/-!
# The exterior of a knot in the 3-sphere

Let `T` be a tubular neighbourhood of a knot in the 3-sphere.  The interior of the exterior
`T.exterior` is an open subset of the sphere which misses the core, so the stereographic
projection from a point of the core embeds it openly into `ℝ³`, and the exterior is orientable.

* `Knot.Tube.nonempty_orientation_exterior`: the exterior is orientable.
* `Knot.Tube.nonempty_homeomorph_boundary_exterior`: its boundary is one torus.
* `Knot.Link.IsCompactComplement.isOrientableTorusBounded`: every compact complement of a knot is
  a compact orientable 3-manifold whose boundary is a torus.
-/

open scoped Manifold EuclideanSpace
open Set Topology

namespace Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

namespace Tube

/-- The interior of the exterior of a knot in the 3-sphere embeds openly into `ℝ³`, so the
exterior is orientable. -/
theorem nonempty_orientation_exterior (T : Tube K) :
    Nonempty (TopManifold.Orientation 3 ↥T.exterior) := by
  have hs : (stereographic' 3 (T 0 (0, 0))).source = {T 0 (0, 0)}ᶜ := stereographic'_source _
  have hi : TopManifold.manifoldInterior 3 ↥T.exterior =
      Subtype.val ⁻¹' (T.closedTubeᶜ : Set _) := by
    ext y
    rw [mem_preimage, mem_compl_iff, T.closedTube_eq]
    constructor
    · intro hy hc
      rcases hc with hc | hc
      · exact y.2 hc
      · exact hy (T.boundary_exterior ▸ hc)
    · intro hy _ hb
      rw [T.boundary_exterior] at hb
      exact hy (Or.inr hb)
  let ι : ↥(TopManifold.manifoldInterior 3 ↥T.exterior) →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun y => ((y : T.exterior) : _)
  have hι : IsOpenEmbedding ι := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    have hr : range ι = T.closedTubeᶜ := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact (Set.ext_iff.1 hi y.1).1 y.2
      · intro hx
        have hx' : x ∈ T.exterior := fun h => hx (T.closedTube_eq ▸ Or.inl h)
        exact ⟨⟨⟨x, hx'⟩, (Set.ext_iff.1 hi ⟨x, hx'⟩).2 hx⟩, rfl⟩
    rw [hr]
    exact T.isClosed_closedTube.isOpen_compl
  have hsub : ∀ y, ι y ∈ (stereographic' 3 (T 0 (0, 0))).source := fun y =>
    hs ▸ T.exterior_subset_compl_center (y : T.exterior).2
  refine TopManifold.nonempty_orientation_of_isOpenEmbedding_euclidean
    (fun y => stereographic' 3 (T 0 (0, 0)) (ι y)) ?_
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((stereographic' 3 (T 0 (0, 0))).continuousOn.comp_continuous hι.continuous hsub)
    (fun a b h => hι.injective ((stereographic' 3 (T 0 (0, 0))).injOn (hsub a) (hsub b) h))
    (fun U hU => ?_)
  rw [← image_image]
  exact (stereographic' 3 (T 0 (0, 0))).isOpen_image_of_subset_source (hι.isOpenMap U hU)
    (by rintro _ ⟨y, -, rfl⟩; exact hsub y)

/-- The boundary of the exterior of a knot is a torus. -/
theorem nonempty_homeomorph_boundary_exterior (T : Tube K) :
    Nonempty (↥(TopManifold.boundary 3 ↥T.exterior) ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := T.nonempty_homeomorph_boundaryTorus 0
  have hsub : T.boundaryTorus 0 ⊆ T.exterior := fun x hx => by
    have h : x ∈ frontier T.exterior := T.frontier_exterior ▸ mem_iUnion.2 ⟨0, hx⟩
    exact (isCompact_exterior T).isClosed.frontier_subset h
  let f : ↥(Subtype.val ⁻¹' T.boundaryTorus 0 : Set ↥T.exterior) ≃ₜ T.boundaryTorus 0 :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun x => ⟨⟨x.1, hsub x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨((Homeomorph.setCongr T.boundary_exterior_knot).trans f).trans e⟩

end Tube

/-- Every compact complement of a knot in the 3-sphere is a compact orientable 3-manifold whose
boundary is one torus. -/
theorem Link.IsCompactComplement.isOrientableTorusBounded
    {X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : K.IsCompactComplement X) :
    IsCompact X ∧ TopManifold.IsTopologicalManifold 3 ↥X ∧
      Nonempty (TopManifold.Orientation 3 ↥X) ∧
        Nonempty (↥(TopManifold.boundary 3 ↥X) ≃ₜ Circle × Circle) := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨T.isCompact_exterior, T.isTopologicalManifold_exterior, T.nonempty_orientation_exterior,
    T.nonempty_homeomorph_boundary_exterior⟩

end Knot
