import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Published2.GeometricComplex.Barycentric

/-!
# Barycentric coordinates and linear extension: the two definitions agree

The proofs take the barycentric coordinate `Canon.bary K v x` and the map `Canon.vertexMap K P` with
given values at the vertices for all points `v`, `x` of the ambient space and all maps `P` on it. On
the vertices and the polyhedron of `K` they are the official ones,
`Published2.GeometricComplex.barycentricCoord` and `Published2.GeometricComplex.linearExtension`,
and elsewhere they are zero.
-/

open Geometry Published2.GeometricComplex Set

namespace Published2.Links.GeometricComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (K : SimplicialComplex ℝ E)

/-- A point of the polyhedron has barycentric coordinates. -/
theorem exists_isBarycentric (x : K.space) : ∃ t, IsBarycentric K x t := by
  classical
  obtain ⟨s, hs, w, hw, hw₁, hx⟩ := Canon.exists_face_mem_openFace K x.2
  let t : E →₀ ℝ := Finsupp.indicator s fun v _ ↦ w v
  have ht : ∀ v ∈ s, t v = w v := fun v hv ↦ Finsupp.indicator_of_mem hv _
  have hts : t.support = s := (Finsupp.support_indicator_subset s _).antisymm fun v hv ↦
    Finsupp.mem_support_iff.2 ((ht v hv).trans_ne (hw v hv).ne')
  refine ⟨t, hts.symm ▸ hs, fun v ↦ ?_, ?_, ?_⟩
  · by_cases hv : v ∈ s
    · exact (ht v hv).symm ▸ (hw v hv).le
    · exact (Finsupp.indicator_of_notMem hv _).ge
  · rw [hts, ← hw₁]
    exact Finset.sum_congr rfl ht
  · rw [hts, ← hx]
    exact Finset.sum_congr rfl fun v hv ↦ congrArg (· • v) (ht v hv)

/-- **Barycentric coordinates.** The coordinate of the proofs is the official one, for every vertex
of the complex and every point of its polyhedron. -/
theorem bary_eq_barycentricCoord (v : K.vertices) (x : K.space) :
    Canon.bary K v x = barycentricCoord K v x := by
  classical
  have h := exists_isBarycentric K x
  rw [barycentricCoord, dif_pos h]
  obtain ⟨hs, h₀, h₁, hx⟩ := h.choose_spec
  conv_lhs => rw [← hx]
  rw [Canon.bary_eq hs (fun v _ ↦ h₀ v) h₁]
  exact ite_eq_left_iff.2 fun h ↦ (Finsupp.notMem_support_iff.1 h).symm

/-- Off the vertices or off the polyhedron the coordinate of the proofs is zero. -/
theorem bary_eq_zero {v x : E} (h : v ∉ K.vertices ∨ x ∉ K.space) : Canon.bary K v x = 0 := by
  classical
  by_cases hx : x ∈ K.space
  · obtain ⟨s, hs, w, hw, hw₁, rfl⟩ := Canon.exists_face_mem_openFace K hx
    rw [Canon.bary_eq_of_pos hs hw hw₁, if_neg]
    exact fun hv ↦ h.elim (fun h ↦ h (K.down_closed hs (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))) fun h ↦ h hx
  · exact dif_neg fun ⟨p, hp, h₀, h₁, e⟩ ↦ hx (Canon.openFace_subset_space hp ⟨p.2, h₀, h₁, e⟩)

/-- **Linear extension.** The map of the proofs with given values at the vertices is the official
linear extension of these values, at every point of the polyhedron. -/
theorem vertexMap_eq_linearExtension (P : E → F) (x : K.space) :
    Canon.vertexMap K P x = linearExtension K (fun v ↦ P v) x := by
  have h : ∑ᶠ v : K.vertices, Canon.bary K v x • P v = linearExtension K (fun v ↦ P v) x :=
    finsum_congr fun v ↦ congrArg (· • P v) (bary_eq_barycentricCoord K v x)
  rw [← h, finsum_set_coe_eq_finsum_mem (f := fun v ↦ Canon.bary K v x • P v)]
  refine (finsum_mem_univ _).symm.trans
    (finsum_mem_inter_support_eq _ _ _ (Set.ext fun v ↦ and_congr_left fun hv ↦ ?_))
  exact iff_of_true trivial (by_contra fun h ↦ hv (by simp [bary_eq_zero K (Or.inl h)]))

/-- Off the polyhedron the map of the proofs is zero. -/
theorem vertexMap_eq_zero (P : E → F) {x : E} (h : x ∉ K.space) : Canon.vertexMap K P x = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun _ ↦ by rw [bary_eq_zero K (Or.inr h), zero_smul]

end Published2.Links.GeometricComplex
