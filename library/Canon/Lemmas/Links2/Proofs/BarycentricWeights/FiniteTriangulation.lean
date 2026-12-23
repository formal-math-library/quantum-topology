/-
The barycentric weights of a finite triangulation.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.Basic
import Canon.Lemmas.Triangulation.Realization

/-!
# Finite triangulations and barycentric weights

A finite triangulation `TriangulationB` is a complex on the vertices `0, …, n - 1` with a
homeomorphism from its realisation in `ℝⁿ` onto the space.  Its barycentric coordinates are
barycentric weights `Manifold3.Weights` of the proofs, with the same closed simplices, and all
weights whose vertices are `0, …, n - 1` are the coordinates of a finite triangulation.

## Main definitions

* `Published2.Links.BarycentricWeights.ofTriangulation`: the weights of a finite triangulation.
* `Published2.Links.BarycentricWeights.toTriangulation`: the triangulation of weights.

## Main results

* `Published2.Links.BarycentricWeights.closedFace_ofTriangulation`: the closed simplices agree.
* `Published2.Links.BarycentricWeights.ofTriangulation_toTriangulation`: the triangulation of
  weights has these weights.
-/

noncomputable section

open Set Manifold3 AbstractSimplicialComplex

namespace Published2.Links.BarycentricWeights

/-! ### Points of the standard simplex -/

section Points

variable {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ}

/-- The positive coordinates of a point of the standard simplex add up to one. -/
theorem sum_filter_pos (hx : x ∈ stdSimplex ℝ (Fin n)) : ∑ v with 0 < x v, x v = 1 := by
  rw [Finset.sum_filter_of_ne fun v _ hv => (hx.1 v).lt_of_ne' hv, hx.2]

/-- A point of the standard simplex is in a face when its positive coordinates are at the vertices
of the face. -/
theorem filter_pos_subset_iff (hx : x ∈ stdSimplex ℝ (Fin n)) :
    Finset.univ.filter (0 < x ·) ⊆ s ↔ x ∈ closedFace s := by
  refine ⟨fun h => ⟨hx, fun v hv => le_antisymm (not_lt.1 fun h' => hv (h (by simpa using h')))
    (hx.1 v)⟩, fun h v hv => ?_⟩
  by_contra hvs
  exact (Finset.mem_filter.1 hv).2.ne' (h.2 v hvs)

end Points

variable {X : Type*} [TopologicalSpace X]

/-! ### The weights of a triangulation -/

section OfTriangulation

variable (T : TriangulationB X)

/-- The barycentric coordinates of a point of a triangulated space. -/
def coord (p : X) : Fin T.numVertices → ℝ := (T.toHomeomorph.symm p).1

theorem exists_coord_mem (p : X) : ∃ s ∈ T.faces, coord T p ∈ closedFace s := by
  obtain ⟨s, hs, h⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm p).2
  exact ⟨s, hs, h⟩

theorem coord_mem_stdSimplex (p : X) : coord T p ∈ stdSimplex ℝ (Fin T.numVertices) :=
  let ⟨_, _, h⟩ := exists_coord_mem T p
  h.1

/-- A point is in a closed simplex when its coordinates are in the face of the standard simplex. -/
theorem mem_simplex_iff {p : X} {s : Finset (Fin T.numVertices)} :
    p ∈ T.simplex s ↔ coord T p ∈ closedFace s := by
  obtain ⟨x, rfl⟩ := T.toHomeomorph.surjective p
  rw [TriangulationB.simplex, T.toHomeomorph.injective.mem_set_image, coord,
    T.toHomeomorph.symm_apply_apply]
  rfl

/-- **The weights of a finite triangulation** are its barycentric coordinates. -/
def ofTriangulation : Weights X (Fin T.numVertices) where
  faces := T.faces
  nonempty := T.nonempty_of_mem
  mono := T.down_closed
  weight v p := coord T p v
  continuous_weight v :=
    (continuous_apply v).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)
  weight_nonneg v p := (coord_mem_stdSimplex T p).1 v
  carrier p := Finset.univ.filter (0 < coord T p ·)
  mem_carrier := by simp
  carrier_mem p := by
    obtain ⟨s, hs, h⟩ := exists_coord_mem T p
    exact T.down_closed s hs _ ((filter_pos_subset_iff h.1).2 h)
      (Finset.nonempty_of_sum_ne_zero ((sum_filter_pos h.1).trans_ne one_ne_zero))
  sum_carrier p := sum_filter_pos (coord_mem_stdSimplex T p)
  eq_of_weight p q h := T.toHomeomorph.symm.injective (Subtype.ext (funext h))
  exists_point s hs w hw hw₁ := by
    have hmem : (s : Set (Fin T.numVertices)).indicator w ∈ closedFace s := by
      refine ⟨⟨fun v => indicator_nonneg hw v, ?_⟩, fun v hv => indicator_of_notMem hv _⟩
      rw [← hw₁, ← Finset.sum_indicator_subset _ (Finset.subset_univ s)]
    refine ⟨T.toHomeomorph ⟨_, mem_iUnion₂.2 ⟨s, hs, hmem⟩⟩, fun v => ?_⟩
    rw [coord, T.toHomeomorph.symm_apply_apply]
  finite_star v := Set.toFinite _
  isCompact_face s hs := by
    have h : {p | Finset.univ.filter (0 < coord T p ·) ⊆ s} = T.simplex s := Set.ext fun p => by
      rw [mem_simplex_iff, ← filter_pos_subset_iff (coord_mem_stdSimplex T p)]
      rfl
    rw [h]
    refine IsCompact.image ?_ T.toHomeomorph.continuous
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 (subset_iUnion₂_of_subset s hs subset_rfl)]
    exact isCompact_closedFace s

/-- **The closed simplices of the weights are those of the triangulation.** -/
theorem closedFace_ofTriangulation (s : Finset (Fin T.numVertices)) :
    (ofTriangulation T).closedFace s = T.simplex s := Set.ext fun p => by
  rw [mem_simplex_iff, ← filter_pos_subset_iff (coord_mem_stdSimplex T p)]
  rfl

end OfTriangulation

/-! ### The triangulation of weights -/

section ToTriangulation

variable {n : ℕ} (W : Weights X (Fin n))

theorem weight_mem_closedFace (p : X) : (W.weight · p) ∈ closedFace (W.carrier p) :=
  ⟨⟨fun v => W.weight_nonneg v p, Weights.sum_eq_one (Finset.subset_univ _)⟩,
    fun _ hv => Weights.weight_eq_zero hv⟩

/-- The points of the space as points of the realisation. -/
def toRealisation (p : X) : ↥(⋃ s ∈ W.faces, closedFace s) :=
  ⟨(W.weight · p), mem_iUnion₂.2 ⟨_, W.carrier_mem p, weight_mem_closedFace W p⟩⟩

theorem bijective_toRealisation : Function.Bijective (toRealisation W) := by
  refine ⟨fun p q h => W.eq_of_weight p q (congrFun (congrArg Subtype.val h)), fun x => ?_⟩
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  obtain ⟨p, hp⟩ := W.exists_point s hs x.1 (fun v _ => hx.1.1 v) (by
    rw [← hx.1.2]
    exact Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hx.2 v hv)
  refine ⟨p, Subtype.ext (funext fun v => (hp v).trans ?_)⟩
  by_cases hv : v ∈ s
  · exact indicator_of_mem (Finset.mem_coe.2 hv) _
  · rw [indicator_of_notMem (by simpa using hv), hx.2 v hv]

include W in
theorem compactSpace_of_weights : CompactSpace X := by
  refine ⟨?_⟩
  have h : (univ : Set X) = ⋃ s ∈ W.faces, W.closedFace s := (eq_univ_of_forall fun p =>
    mem_iUnion₂.2 ⟨_, W.carrier_mem p, (subset_rfl : W.carrier p ⊆ W.carrier p)⟩).symm
  rw [h]
  exact (Set.toFinite _).isCompact_biUnion fun s hs => W.isCompact_face s hs

/-- **The triangulation of weights** with the vertices `0, …, n - 1`. -/
def toTriangulation (hW : ∀ v, {v} ∈ W.faces) : TriangulationB X where
  numVertices := n
  faces := W.faces
  nonempty_of_mem := W.nonempty
  down_closed := W.mono
  singleton_mem := hW
  toHomeomorph :=
    have := compactSpace_of_weights W
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_toRealisation W))
      ((continuous_pi W.continuous_weight).subtype_mk _)).symm

/-- **The triangulation of weights has these weights.** -/
theorem ofTriangulation_toTriangulation (hW : ∀ v, {v} ∈ W.faces) :
    ofTriangulation (toTriangulation W hW) = W :=
  weights_ext rfl rfl

end ToTriangulation

end Published2.Links.BarycentricWeights

end
