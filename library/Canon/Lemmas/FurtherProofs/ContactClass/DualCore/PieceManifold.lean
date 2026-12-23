/-
A handlebody without an open tube in it is a manifold with boundary.
-/
import Canon.Lemmas.Knot.TubeExteriorManifold
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Handlebodies without a tube

A handlebody in a three-manifold without an open tube inside it is a topological manifold, with
boundary the surface of the handlebody and the boundary torus of the tube.

## Main result

* `FurtherProofs.ContactClass.DualCore.isTopologicalManifold_sdiff_openTube`
-/

open scoped Manifold ContDiff
open Set Topology TopManifold

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

section Germ

variable {M : Type*} [TopologicalSpace M] {n : ℕ} [NeZero n] {P N O : Set M} {x : M}

/-- Two sets that agree near a point have the same charts and boundary there. -/
theorem exists_chart_and_mem_boundary_iff (hO : IsOpen O) (h : O ∩ P = O ∩ N) (hx : x ∈ O)
    (hP : x ∈ P) (hN : x ∈ N) (hm : IsTopologicalManifold n P) :
    (∃ Φ : OpenPartialHomeomorph N (EuclideanHalfSpace n), ⟨x, hN⟩ ∈ Φ.source) ∧
      ((⟨x, hN⟩ : N) ∈ boundary n N ↔ (⟨x, hP⟩ : P) ∈ boundary n P) := by
  have hsub : O ∩ P ⊆ N := h ▸ inter_subset_right
  have h1 : IsOpenEmbedding (inclusion (inter_subset_right : O ∩ P ⊆ P)) := by
    refine .inclusion _ ?_
    convert hO.preimage (continuous_subtype_val (p := (· ∈ P))) using 1
    ext y
    simp
  have h2 : IsOpenEmbedding (inclusion hsub) := by
    refine .inclusion _ ?_
    rw [h]
    convert hO.preimage (continuous_subtype_val (p := (· ∈ N))) using 1
    ext y
    simp
  let y : ↥(O ∩ P) := ⟨x, hx, hP⟩
  exact ⟨(IsTopologicalManifold.of_isOpenEmbedding hm h1).exists_halfSpace_chart_apply h2 y,
    (mem_boundary_iff_of_isOpenEmbedding h2 y).trans
      (mem_boundary_iff_of_isOpenEmbedding h1 y).symm⟩

end Germ

variable {M : Type*} [TopologicalSpace M] [T2Space M] {n : ℕ} {U S : Set M} [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- A handlebody without an open tube in it is a manifold. -/
theorem isTopologicalManifold_sdiff_openTube (hSU : S ⊆ U) (e : U ≃ₜ Manifold3.handlebody n)
    (he : ∀ x : U, (x : M) ∈ S ↔ (e x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody n))
    (hT : T.closedTube ⊆ interior U) :
    IsTopologicalManifold 3 ↥(U \ T.openTube) ∧
      Subtype.val '' boundary 3 ↥(U \ T.openTube) = S ∪ T.boundaryTorus 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hsub : T.openTube ⊆ T.closedTube := T.closedTube_eq ▸ subset_union_left
  have hU' : IsTopologicalManifold 3 U := isTopologicalManifold_of_forall_exists_chart
    (Manifold3.exists_halfSpaceChart_of_homeomorph_handlebody e)
  have hS : ∀ x : U, x ∈ boundary 3 U ↔ (x : M) ∈ S := fun x =>
    (Manifold3.mem_boundary_iff_of_homeomorph_handlebody e x).trans (he x).symm
  have hoff : ∀ x : ↥(U \ T.openTube), (x : M) ∉ T.closedTube →
      (∃ Φ : OpenPartialHomeomorph ↥(U \ T.openTube) (EuclideanHalfSpace 3), x ∈ Φ.source) ∧
        (x ∈ boundary 3 ↥(U \ T.openTube) ↔ (x : M) ∈ S) := fun x hx => by
    rw [← hS ⟨x, x.2.1⟩]
    refine exists_chart_and_mem_boundary_iff T.isClosed_closedTube.isOpen_compl ?_ hx x.2.1 x.2 hU'
    ext y
    have := @hsub y
    simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
    tauto
  have hon : ∀ x : ↥(U \ T.openTube), (x : M) ∈ T.closedTube →
      (∃ Φ : OpenPartialHomeomorph ↥(U \ T.openTube) (EuclideanHalfSpace 3), x ∈ Φ.source) ∧
        (x ∈ boundary 3 ↥(U \ T.openTube) ↔ (x : M) ∈ T.boundaryTorus 0) := fun x hx => by
    have h1 := T.boundary_exterior_knot
    have h2 := exists_chart_and_mem_boundary_iff (n := 3) (O := interior U) (P := T.exterior)
      (N := U \ T.openTube) isOpen_interior (by
        ext y
        have := @interior_subset _ _ U y
        simp only [mem_inter_iff, mem_sdiff, Knot.Tube.exterior, mem_compl_iff]
        tauto) (hT hx) x.2.2 x.2 T.isTopologicalManifold_exterior
    rwa [h1] at h2
  refine ⟨isTopologicalManifold_of_forall_exists_chart fun x => ?_, ?_⟩
  · by_cases hx : (x : M) ∈ T.closedTube
    · exact (hon x hx).1
    · exact (hoff x hx).1
  have hSi : Disjoint S (interior U) := disjoint_left.2 fun x hx hi => by
    have h1 := (mem_boundary_iff_of_isOpenEmbedding (n := 3) (IsOpenEmbedding.inclusion
      interior_subset (isOpen_interior.preimage continuous_subtype_val)) ⟨x, hi⟩).1
        ((hS ⟨x, hSU hx⟩).2 hx)
    rwa [boundary_subtype_of_isOpen isOpen_interior, boundary_eq_empty_of_chartedSpace] at h1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases h : (y : M) ∈ T.closedTube
    · exact .inr ((hon y h).2.1 hy)
    · exact .inl ((hoff y h).2.1 hy)
  · rintro (hx | hx)
    · have hc : x ∉ T.closedTube := fun h => disjoint_left.1 hSi hx (hT h)
      exact ⟨⟨x, hSU hx, fun h => hc (hsub h)⟩, (hoff _ hc).2.2 hx, rfl⟩
    · have hc : x ∈ T.closedTube := T.closedTube_eq ▸ .inr (mem_iUnion.2 ⟨0, hx⟩)
      exact ⟨⟨x, interior_subset (hT hc), T.boundaryTorus_subset_exterior 0 hx⟩,
        (hon _ hc).2.2 hx, rfl⟩

end FurtherProofs.ContactClass.DualCore

end
