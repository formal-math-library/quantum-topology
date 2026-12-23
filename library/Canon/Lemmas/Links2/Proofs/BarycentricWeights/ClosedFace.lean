/-
The closed simplices of barycentric weights and the cells of a triangulation.
-/
import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Schema
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.Basic

/-!
# Closed simplices

For a space with barycentric weights the proofs take as closed simplex of a set of vertices the
points whose weights vanish at all other vertices.  For the simplices this is the official closed
simplex of the triangulation, the image of the convex hull of the vertices.  In particular, for a
triangulation of a surface it is the official cell `SurfaceTriangulation.cell`.

## Main results

* `Published2.Links.BarycentricWeights.closedFace_eq_image`: closed simplices in any triangulation.
* `Published2.Links.BarycentricWeights.existsUnique_weights_surfaceTriangulation`: a triangulation
  of a surface has exactly one system of barycentric weights.
* `Published2.Links.BarycentricWeights.closedFace_eq_cell`: its closed simplices are the cells.
-/

open Set Topology Manifold3
open Geometry (SimplicialComplex)

namespace Published2.Links.BarycentricWeights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- For weights which are the barycentric coordinates of a triangulation the closed simplex of the
proofs is the image of the convex hull of its vertices, for each simplex. -/
theorem closedFace_eq_image {W : Weights M V} {K : SimplicialComplex ℝ E} {e : V → E}
    {f : K.space → M} (h : IsCoordinates W K e f) {s : Finset V} (hs : s ∈ W.faces) :
    W.closedFace s = f '' {x | (x : E) ∈ convexHull ℝ (e '' (s : Set V))} := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨x, rfl⟩ := h.surjective p
    refine ⟨x, ?_, rfl⟩
    rw [mem_ofPred_eq, ← h.sum_eq x]
    exact (convex_convexHull ℝ _).sum_mem (fun v _ => W.weight_nonneg v _) (W.sum_carrier _)
      fun v hv => subset_convexHull ℝ _ (mem_image_of_mem e (hp hv))
  · rintro ⟨x, hx, rfl⟩
    -- the point as a combination of the vertices, indexed by the vertices of the weights
    obtain ⟨w, hw, hw₁, hwx⟩ : ∃ w : V → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧
        ∑ v ∈ s, w v • e v = (x : E) := by
      have hx' : (x : E) ∈ convexHull ℝ (e '' (s : Set V)) := hx
      have : Nonempty V := (W.nonempty s hs).to_type
      rw [convexHull_eq] at hx'
      obtain ⟨ι, t, c, z, hc, hc₁, hz, hzx⟩ := hx'
      rw [Finset.centerMass_eq_of_sum_1 _ _ hc₁] at hzx
      choose! u hus huz using hz
      refine ⟨fun v => ∑ i ∈ t with u i = v, c i, fun v _ => Finset.sum_nonneg fun i hi =>
        hc i (Finset.mem_filter.1 hi).1, ?_, ?_⟩
      · rw [← hc₁]
        exact Finset.sum_fiberwise_of_maps_to (fun i hi => hus i hi) c
      · rw [← hzx, ← Finset.sum_fiberwise_of_maps_to (fun i hi => hus i hi) fun i => c i • z i]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi => by
          rw [← (Finset.mem_filter.1 hi).2, huz i (Finset.mem_filter.1 hi).1]
    obtain ⟨y, hy, hyw⟩ := h.exists_eq hs hw hw₁
    obtain rfl : x = y := Subtype.ext (hwx.symm.trans hy.symm)
    intro v hv
    by_contra hvs
    have h0 := W.mem_carrier.1 hv
    rw [hyw, indicator_of_notMem (by simpa using hvs)] at h0
    exact lt_irrefl _ h0

variable {Y : Type*} [TopologicalSpace Y] {P : PLManifold 2 Y}

/-- An official triangulation of a surface has exactly one system of barycentric weights. -/
theorem existsUnique_weights_surfaceTriangulation (Δ : SurfaceTriangulation P) :
    ∃! W : Weights Y (ℕ → ℝ), IsCoordinates W Δ.complex.1 id Δ.homeo := by
  have hfin : Δ.complex.1.faces.Finite := Δ.complex.2.1
  refine existsUnique_weights (fun v => hfin.subset fun s hs => hs.1) Δ.homeo.bijective
    (fun s hs => Δ.homeo.continuous.comp (by fun_prop)) fun φ hφ => ?_
  have := hfin.to_subtype
  have h : Continuous fun x => φ (Δ.homeo x) := by
    refine (locallyFinite_of_finite fun s : Δ.complex.1.faces =>
      {x : Δ.complex.1.space | (x : ℕ → ℝ) ∈ convexHull ℝ ((s : Finset (ℕ → ℝ)) : Set (ℕ → ℝ))}
      ).continuous ?_ (fun s => ?_) fun s => ?_
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.2
      exact mem_iUnion.2 ⟨⟨s, hs⟩, hx⟩
    · exact (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.preimage
        continuous_subtype_val
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hφ s.1 s.2).comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun x => x.2)
  exact (h.comp Δ.homeo.symm.continuous).congr fun p => by simp

/-- For the barycentric weights of a triangulation of a surface the closed simplices of the proofs
are the official cells of the triangulation, for each simplex. -/
theorem closedFace_eq_cell (Δ : SurfaceTriangulation P) {W : Weights Y (ℕ → ℝ)}
    (h : IsCoordinates W Δ.complex.1 id Δ.homeo) {s : Finset (ℕ → ℝ)}
    (hs : s ∈ Δ.complex.1.faces) : W.closedFace s = Δ.cell s := by
  have hs' : s ∈ W.faces := by
    obtain ⟨t, ht, hst⟩ := (h.mem_faces_iff s).1 hs
    rwa [Finset.coe_injective (hst.trans (image_id _))]
  rw [closedFace_eq_image h hs', image_id]
  rfl

end Published2.Links.BarycentricWeights
