import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Lemmas.Links2.SimplicialCohomology.DegreeOne
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cocycle

/-!
# Surfaces on which every cocycle is a coboundary

The proofs ask of a finite set `T` of triangles that every function on the edges with values modulo
2 and an even total on each triangle be the change of a function of the vertices.  This is the
vanishing of the first simplicial cohomology, with coefficients modulo 2, of the complex that `T`
generates.

## Main results

* `Published2.Links.TriangleSurface.hasTrivialCocycles_iff`: the two conditions agree.
-/

open Finset Published2.SimplicialCohomology

namespace Published2.Links.TriangleSurface

variable {α : Type*}

/-- The sum over the sides of a triangle, opposite to its vertices. -/
theorem sum_powersetCard_two [DecidableEq α] {M : Type*} [AddCommMonoid M] {t : Finset α}
    (ht : t.card = 3) (c : Finset α → M) :
    ∑ e ∈ t.powersetCard 2, c e = ∑ v ∈ t, c (t.erase v) := by
  have h : t.powersetCard 2 = t.image (t.erase ·) := by
    refine (eq_of_subset_of_card_le (image_subset_iff.2 fun v hv => mem_powersetCard.2
      ⟨erase_subset _ _, by rw [card_erase_of_mem hv, ht]⟩) ?_).symm
    rw [card_image_of_injOn t.erase_injOn, card_powersetCard, ht]
    rfl
  rw [h, sum_image t.erase_injOn]

/-- Let `T` be a finite set of triangles whose vertices are totally ordered.  Every function on the
edges with an even total on each triangle is the change of a function of the vertices, in the sense
of `Canon.TriangleSurface.HasTrivialCocycles`, exactly when the complex that `T` generates has no
first cohomology with coefficients modulo 2. -/
theorem hasTrivialCocycles_iff [LinearOrder α] {T : Finset (Finset α)} (hT : ∀ t ∈ T, t.card = 3) :
    Canon.TriangleSurface.HasTrivialCocycles T ↔
      Subsingleton (cohomology (complex T).addSingletons (ZMod 2) (ZMod 2) 1) := by
  have hmem : ∀ s : Finset α, s.card ≠ 1 → (s ∈ (complex T).addSingletons ↔ s ∈ complex T) :=
    fun s hs => or_iff_left fun h => hs (card_eq_one.2 h)
  rw [SimplicialCohomology.subsingleton_cohomology_one_zmod_two_iff]
  refine forall_congr' fun c => imp_congr ?_ (exists_congr fun f => ?_)
  · refine forall_congr' fun t => ⟨fun h ht h3 => ?_, fun h ht => ?_⟩
    · rw [← sum_powersetCard_two h3]
      exact h ((mem_complex_iff_mem hT three_ne_zero h3).1 ((hmem t (by omega)).1 ht))
    · rw [sum_powersetCard_two (hT t ht)]
      exact h ((hmem t (by rw [hT t ht]; decide)).2
        ((mem_complex_iff_mem hT three_ne_zero (hT t ht)).2 ht)) (hT t ht)
  · refine forall_congr' fun e => ⟨fun h he h2 => ?_, fun h he => ?_⟩
    · exact h ((mem_complex_iff_mem_edges h2).1 ((hmem e (by omega)).1 he))
    · have h2 := (Canon.TriangleSurface.mem_edges.1 he).1
      exact h ((hmem e (by omega)).2 ((mem_complex_iff_mem_edges h2).2 he)) h2

end Published2.Links.TriangleSurface
