import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SimplexHeight

/-!
# Weights of faces and coordinates in the barycentric subdivision

The proofs about triangulated manifolds use the weight `Canon.faceWeight` of a face of a finite
simplicial complex at a point of the surrounding vector space.  It is the barycentric coordinate
`Published2.BarycentricSubdivision.coordinate` of the point at the barycentre of the face.  This
holds for all sets of vertices and at all points, also off the polyhedron, where both are zero.

## Main statements

* `Published2.Links.BarycentricSubdivision.bary_weightedSum`: the coordinates with respect to the
  complex agree.
* `Published2.Links.BarycentricSubdivision.faceWeight_eq_coordinate`: the coordinates with respect
  to the subdivision agree.
-/

open Geometry.SimplicialComplex Published2.BarycentricSubdivision

namespace Published2.Links.BarycentricSubdivision

/-- The weight of a nonempty set in terms of the least value on the set and the greatest one off the
set. -/
theorem nestedWeight_eq {α : Type*} [DecidableEq α] {V s : Finset α} {b : α → ℝ} (h0 : ∀ v, 0 ≤ b v)
    (hV : ∀ v, v ∉ V → b v = 0) (hs : s.Nonempty) :
    Canon.nestedWeight V b s =
      s.card * max 0 ((⨅ v : s, b v) - ⨆ w : {w // w ∉ s}, b w) := by
  have hfold : 0 ≤ (V \ s).fold max 0 b := Finset.le_fold_max _ |>.2 (Or.inl le_rfl)
  have hle : ∀ w : {w // w ∉ s}, b w ≤ (V \ s).fold max 0 b := fun w => by
    by_cases hw : (w : α) ∈ V
    · exact Finset.le_fold_max _ |>.2 (Or.inr ⟨w, Finset.mem_sdiff.2 ⟨hw, w.2⟩, le_rfl⟩)
    · rwa [hV _ hw]
  have hsup : (V \ s).fold max 0 b = ⨆ w : {w // w ∉ s}, b w := by
    refine le_antisymm (Finset.fold_max_le _ |>.2 ⟨Real.iSup_nonneg fun w => h0 w, fun v hv => ?_⟩)
      (Real.iSup_le hle hfold)
    exact le_ciSup (f := fun w : {w // w ∉ s} => b w) ⟨_, by rintro _ ⟨w, rfl⟩; exact hle w⟩
      ⟨v, (Finset.mem_sdiff.1 hv).2⟩
  rw [Canon.nestedWeight, dif_pos hs, hsup, Finset.inf'_eq_csInf_image, sInf_image']
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Geometry.SimplicialComplex ℝ E}

/-- The barycentric coordinates of a point of a geometric complex are the coordinates of the
corresponding point of the polyhedron of its abstract complex. -/
theorem bary_weightedSum [DecidableEq E] {y : E →₀ ℝ}
    (hy : y ∈ K.toPreAbstractSimplicialComplex.realization.space) (v : E) :
    Canon.bary K v (weightedSum E y) = y v := by
  obtain ⟨h0, h1, hs⟩ := (mem_space_onFinsupp_iff_support _ _).1 hy
  have hz : ∀ i, i ∉ y.support → y i = 0 := fun i hi => Finsupp.notMem_support_iff.1 hi
  rw [weightedSum_eq_sum hz,
    Canon.bary_eq hs (fun i _ => h0 i) ((coordSum_eq_sum hz).symm.trans h1)]
  split_ifs with hv
  · rfl
  · exact (hz v hv).symm

/-- Off the polyhedron the barycentric coordinates are zero. -/
theorem bary_of_notMem {x : E} (hx : x ∉ K.space) (v : E) : Canon.bary K v x = 0 := by
  rw [Canon.bary, dif_neg]
  rintro ⟨p, hp, h0, h1, rfl⟩
  exact hx (mem_space_iff.2 ⟨p.1, hp, Finset.mem_convexHull'.2 ⟨p.2, fun v hv => (h0 v hv).le, h1,
    rfl⟩⟩)

/-- The weight of a set of vertices of a finite complex at a point `x` is the barycentric coordinate
of the point at the barycentre of this set with respect to the first barycentric subdivision.  Here
`y` is the family of the barycentric coordinates of `x` with respect to the complex. -/
theorem faceWeight_eq_coordinate [DecidableEq E] (hK : K.faces.Finite) (s : Finset E) (x : E)
    {y : E →₀ ℝ} (hy : ∀ v, y v = Canon.bary K v x) :
    Canon.faceWeight hK s x = coordinate K.toPreAbstractSimplicialComplex y s := by
  by_cases hx : x ∈ K.space
  · obtain ⟨y', hy', rfl⟩ := (image_weightedSum_space K).ge hx
    obtain rfl : y = y' := Finsupp.ext fun v => by rw [hy, bary_weightedSum hy']
    obtain ⟨h0, -, hs⟩ := (mem_space_onFinsupp_iff_support _ _).1 hy'
    rcases s.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨c, hc⟩ := exists_isCoordinates_iff.2 hy'
      rw [hc.coordinate_eq, hc.weight_empty]
      simp [Canon.faceWeight, Canon.nestedWeight]
    · rw [coordinate_eq_iInf_sub_iSup hy' hne, Canon.faceWeight,
        nestedWeight_eq (fun v => hy v ▸ h0 v) (fun v hv => ?_) hne]
      · simp only [hy]
      · rw [← hy]
        exact Finsupp.notMem_support_iff.1 fun h => hv (Canon.subset_vertices hK hs h)
  · obtain rfl : y = 0 := Finsupp.ext fun v => by rw [hy, bary_of_notMem hx, Finsupp.zero_apply]
    rw [coordinate_of_notMem fun h => zero_ne_one
      ((map_zero (coordSum E)).symm.trans ((mem_space_onFinsupp_iff_support _ _).1 h).2.1)]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp [Canon.faceWeight, Canon.nestedWeight]
    · simp [Canon.faceWeight, nestedWeight_eq, bary_of_notMem hx, hne]

end Published2.Links.BarycentricSubdivision
