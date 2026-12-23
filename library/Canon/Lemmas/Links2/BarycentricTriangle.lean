/-
Points of a triangle with given coordinates in the barycentric subdivision.
-/
import Canon.Lemmas.Links2.BarycentricSubdivision.Coordinate
import Canon.Triangulation.Basic
import Mathlib.Data.Finsupp.Fintype

/-!
# The barycentric subdivision of a triangle

The segment from the midpoint of an edge of a triangle to the barycentre of the triangle is an edge
of the barycentric subdivision, and its points have any two given coordinates of sum one at these
two ends.

* `Published2.BarycentricSubdivision.exists_triangle_point`
-/

namespace Published2.BarycentricSubdivision

/-- A triangle has a point with the coordinate `a` at the midpoint of an edge and `1 - a` at the
barycentre of the triangle. So the vertices and edges have the weight `a` at this point. -/
theorem exists_triangle_point {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ y ∈ (⊤ : AbstractSimplicialComplex (Fin 3)).stdRealization,
      (∀ s, coordinate (⊤ : AbstractSimplicialComplex (Fin 3)).1
        (Finsupp.equivFunOnFinite.symm y) s =
          if s = {0, 1} then a else if s = Finset.univ then 1 - a else 0) ∧
      ∑ s with s.card ≤ 2, coordinate (⊤ : AbstractSimplicialComplex (Fin 3)).1
        (Finsupp.equivFunOnFinite.symm y) s = a ∧
      ∑ s with 3 ≤ s.card, coordinate (⊤ : AbstractSimplicialComplex (Fin 3)).1
        (Finsupp.equivFunOnFinite.symm y) s = 1 - a := by
  obtain ⟨c, hc⟩ : ∃ c, c = Finsupp.single ({0, 1} : Finset (Fin 3)) a +
    Finsupp.single Finset.univ (1 - a) := ⟨_, rfl⟩
  have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hsupp : c.support = {{0, 1}, Finset.univ} := by
    have hd : Disjoint (Finsupp.single ({0, 1} : Finset (Fin 3)) a).support
        (Finsupp.single (Finset.univ : Finset (Fin 3)) (1 - a)).support := by
      rw [Finsupp.support_single _ h0.ne', Finsupp.support_single _ (sub_pos.2 h1).ne']
      exact Finset.disjoint_singleton.2 hne
    rw [hc, Finsupp.support_add_eq hd, Finsupp.support_single _ h0.ne',
      Finsupp.support_single _ (sub_pos.2 h1).ne']
    rfl
  have hc0 : c {0, 1} = a := by simp [hc, hne.symm]
  have hc1 : c Finset.univ = 1 - a := by simp [hc, hne]
  obtain ⟨x, h⟩ : ∃ x, IsCoordinates (⊤ : AbstractSimplicialComplex (Fin 3)).1 x c := by
    refine ⟨_, ?_, fun s => ?_, ?_, rfl⟩
    · rw [hsupp]
      refine ⟨by simp, fun s hs => ?_, fun s hs t ht _ => ?_⟩
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · exact Finset.insert_nonempty _ _
        · exact Finset.mem_singleton.1 hs ▸ Finset.univ_nonempty
      · rcases Finset.mem_insert.1 ht with rfl | ht
        · rcases Finset.mem_insert.1 hs with rfl | hs
          · exact Or.inl subset_rfl
          · exact Or.inr (Finset.mem_singleton.1 hs ▸ Finset.subset_univ _)
        · exact Or.inl (Finset.mem_singleton.1 ht ▸ Finset.subset_univ _)
    · rw [hc, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> linarith
    · rw [hsupp, Finset.sum_pair hne, hc0, hc1]
      ring
  refine ⟨Finsupp.equivFunOnFinite x, ?_, fun s => ?_, ?_, ?_⟩
  · obtain ⟨s, hs, h2, h3, h4⟩ := (Geometry.SimplicialComplex.mem_space_onFinsupp _ _).1
      (exists_isCoordinates_iff.1 ⟨c, h⟩)
    refine Set.mem_iUnion₂.2 ⟨s, hs, ⟨h2, ?_⟩, h4⟩
    rw [← h3]
    exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => h4 i hi).symm
  · rw [Equiv.symm_apply_apply, h.coordinate_eq, hc, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    simp only [eq_comm (b := s)]
    split_ifs with h2 h3
    · exact absurd (h2.symm.trans h3) hne
    all_goals simp
  · rw [Equiv.symm_apply_apply, Finset.sum_congr rfl fun s _ => h.coordinate_eq s, hc]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  · rw [Equiv.symm_apply_apply, Finset.sum_congr rfl fun s _ => h.coordinate_eq s, hc]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]

end Published2.BarycentricSubdivision
