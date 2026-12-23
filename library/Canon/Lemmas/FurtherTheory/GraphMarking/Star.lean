/-
The stars which are the standard markings without cuts of the standard spheres.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.Legs
import Canon.Surface.GraphMarking

/-!
# The star of a standard sphere

The star has one edge for each boundary circle, and each edge enters the inside of the sphere.

## Main results

* `FurtherTheory.IsStandardGraph.ncard_eq`: the number of the edges.
* `FurtherTheory.IsStandardGraph.edge`: where they lie.
-/

open Set Surface.Planar

namespace FurtherTheory

variable {R : ℝ} {a : Finset ℂ} {G D : Set (Set ℂ)}

/-- The standard graph of a sphere with `n` holes has `n` edges, and one of them is
distinguished. -/
theorem IsStandardGraph.ncard_eq (h : IsStandardGraph R a G D) :
    G.ncard = a.card + 1 ∧ D.ncard = 1 ∧ D ⊆ G := by
  obtain ⟨ha, -, v, hv, hv', rfl, rfl⟩ := h
  have hR := half_lt_of_vertex hv hv'
  refine ⟨?_, ncard_singleton _, singleton_subset_iff.2 (mem_image_of_mem _ (Or.inl rfl))⟩
  rw [(injOn_segment ha hv hv').ncard_image, ncard_vertices hR fun z hz => (ha z hz).1]

/-- The edges of a standard graph lie in the disc with holes and enter its inside. -/
theorem IsStandardGraph.edge (h : IsStandardGraph R a G D) {A : Set ℂ} (hA : A ∈ G) :
    A ⊆ holedDisc R a ∧ (A ∩ openHoledDisc R a).Nonempty := by
  obtain ⟨ha, -, v, hv, hv', rfl, rfl⟩ := h
  obtain ⟨p, hp, rfl⟩ := hA
  exact ⟨segment_subset_holedDisc ha hv hv' hp, v, left_mem_segment ℝ v p, vertex_mem ha hv hv'⟩

end FurtherTheory
