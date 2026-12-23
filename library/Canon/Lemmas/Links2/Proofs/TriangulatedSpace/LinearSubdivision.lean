import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Carried
import Canon.Published2.TriangulatedSpace.Subdivision

/-!
# Linear subdivisions of a triangulated space

In the proof that the one-loop torsion is invariant, a triangulation `A` of a space subdivides a
triangulation `T` linearly when the barycentric coordinates with respect to `T` are linear in those
with respect to `A`. These are the official linear subdivisions, and simplices have the official
carriers.

## Main results

* `Published2.Links.TriangulatedSpace.isLinearSubdivision_iff`: the linear subdivisions.
* `Published2.Links.TriangulatedSpace.carrierFace_eq`: the carriers of simplices.
-/

open AbstractSimplicialComplex SpineCalculus.Singular

namespace Published2.Links.TriangulatedSpace

variable {X : Type*} [TopologicalSpace X] (T A : TriangulationB X)

/-- **Carriers of simplices.**  For two triangulations of a space, the carrier in the first of a set
of vertices of the second is the official one. -/
theorem carrierFace_eq (s : Finset (Fin A.numVertices)) :
    SpineCalculus.carrierFace T A s = Published2.TriangulatedSpace.carrier A T s := by
  ext v
  rw [SpineCalculus.carrierFace, Published2.TriangulatedSpace.carrier, Finset.mem_filter_univ,
    Finset.mem_biUnion]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [Triangulation.carrier, Finset.mem_filter_univ]
  rfl

/-- An affine map on a point of the standard simplex is the weighted sum of its values at the
vertices. -/
private theorem affineMap_apply {m n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] (Fin m → ℝ)) {y : Fin n → ℝ}
    (hy : ∑ i, y i = 1) : f y = ∑ i, y i • f (Pi.single i 1) := by
  have h : y = Finset.univ.affineCombination ℝ (fun i => (Pi.single i 1 : Fin n → ℝ)) y := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hy]
    exact (pi_eq_sum_univ' y)
  conv_lhs => rw [h]
  rw [Finset.map_affineCombination _ _ _ hy,
    Finset.univ.affineCombination_eq_linear_combination _ _ hy]
  rfl

/-- **Linear subdivisions.**  For two triangulations of a space, the second subdivides the first
linearly in the sense of the proofs if and only if it is an official linear subdivision of it. -/
theorem isLinearSubdivision_iff :
    SpineCalculus.IsLinearSubdivision T A ↔
      Published2.TriangulatedSpace.IsLinearSubdivision A T := by
  constructor
  · intro h s hs
    refine ⟨_, h.carrierFace_mem hs, h.carrier_subset_iff.2 subset_rfl,
      (Fintype.linearCombination ℝ fun i => coords T (A.vertex i)).toAffineMap, fun x _ => ?_⟩
    have := h (A.toHomeomorph.symm x)
    rw [A.toHomeomorph.apply_symm_apply] at this
    exact this
  · rintro h ⟨y, hy⟩
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨t, -, -, f, hf⟩ := h s hs
    have key (x : X) (hx : x ∈ A.simplex s) : coords T x = f (coords A x) := hf x hx
    rw [key _ ⟨_, hys, rfl⟩, coords_toHomeomorph, affineMap_apply f hys.1.2]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [key (A.vertex i) ((mem_carrier_iff A).2 ?_), coords_vertex]
      rw [coords_vertex]
      exact single_mem_closedFace hi
    · simp only [hys.2 i hi, zero_smul]

end Published2.Links.TriangulatedSpace
