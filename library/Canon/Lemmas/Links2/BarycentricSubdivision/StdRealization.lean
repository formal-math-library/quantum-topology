import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Triangulation.Basic

/-!
# Barycentric coordinates in the standard realisation

## Main results

* `Published2.BarycentricSubdivision.exists_isCoordinates`: the points of the standard realisation
  of a finite complex have coordinates with respect to the barycentric subdivision.
* `Published2.BarycentricSubdivision.isCoordinates_of_apply_eq`: how to recognise them.
-/

open AbstractSimplicialComplex

namespace Published2.BarycentricSubdivision

variable {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V} {x : K.stdRealization}
  {c : Finset V →₀ ℝ}

/-- The points of a triangulation have coordinates in the barycentric subdivision. -/
theorem exists_isCoordinates (x : K.stdRealization) : ∃ c,
    IsCoordinates K.toPreAbstractSimplicialComplex (Finsupp.equivFunOnFinite.symm x.1) c := by
  classical
  obtain ⟨s, hs, hx⟩ := Set.mem_iUnion₂.1 x.2
  refine exists_isCoordinates_iff.2 ((Geometry.SimplicialComplex.mem_space_onFinsupp _ _).2
    ⟨s, hs, fun v => hx.1.1 v, ?_, fun v hv => hx.2 v hv⟩)
  rw [← hx.1.2]
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => hx.2 v hv

/-- A family of weights on a chain of faces consists of the coordinates of a point as soon as it
gives the coordinates of this point with respect to the triangulation. -/
theorem isCoordinates_of_apply_eq [DecidableEq V]
    (hc : c.support ∈ (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).faces)
    (h0 : ∀ s, 0 ≤ c s) (h1 : ∑ s ∈ c.support, c s = 1)
    (hx : ∀ v, x.1 v = ∑ s ∈ c.support with v ∈ s, c s / s.card) :
    IsCoordinates K.toPreAbstractSimplicialComplex (Finsupp.equivFunOnFinite.symm x.1) c := by
  refine ⟨hc, h0, h1, Finsupp.ext fun v => ?_⟩
  rw [Finsupp.equivFunOnFinite_symm_apply_apply, hx, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finsupp.smul_apply, centroid_single_apply (K.isRelLowerSet_faces (hc.2.1 s hs)).1]
  split_ifs <;> simp [div_eq_mul_inv]

/-- The simplices with a weight at a point of a face lie in this face. -/
theorem subset_of_mem_closedFace (h : IsCoordinates K.toPreAbstractSimplicialComplex
    (Finsupp.equivFunOnFinite.symm x.1) c) {f s : Finset V} (hx : x.1 ∈ closedFace f)
    (hs : c s ≠ 0) : s ⊆ f := by
  classical
  intro v hv
  by_contra hvf
  have h0 := h.apply_eq v
  rw [Finsupp.equivFunOnFinite_symm_apply_apply, hx.2 v hvf] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ =>
    div_nonneg (h.nonneg s) (Nat.cast_nonneg s.card)).1 h0.symm s
    (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hs, hv⟩)
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨v, hv⟩).ne'
  exact hs ((div_eq_zero_iff.1 h1).resolve_right hcard)

end Published2.BarycentricSubdivision
