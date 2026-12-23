import Canon.Published2.Pseudomanifold.Boundary
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.StarCell

/-!
# The boundary sides of a listed surface

A surface is given by the list of its triangles, which generate a simplicial complex. A side of a
triangle that no other triangle has is a simplex of the boundary of this complex, and only these
sides are.
-/

namespace Published2.Links.Pseudomanifold

open NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)} {t : Finset (Fin (c.1 + 1))} {a : Fin (c.1 + 1)}

/-- The side of the triangle `t` opposite to its corner `a` is a boundary side exactly when it lies
in the boundary of the complex of the surface. -/
theorem isBoundarySide_iff (ht : IsTriangle c t) (ha : a ∈ t) :
    IsBoundarySide c t a ↔ (t.erase a).map Canon.unitVertex ∈
      Published2.Pseudomanifold.boundary (listComplex c).toPreAbstractSimplicialComplex 2 := by
  have hcard : ((t.erase a).map Canon.unitVertex).card = 2 := by
    rw [Finset.card_map, Finset.card_erase_of_mem ha, ht.1]
  constructor
  · intro h
    refine ⟨Finset.card_pos.1 (hcard ▸ two_pos), _, ?_, subset_rfl, hcard, t.map Canon.unitVertex,
      ⟨ht.mem_faces, Finset.map_subset_map.2 (Finset.erase_subset _ _),
        (Finset.card_map _).trans ht.1⟩, ?_⟩
    · exact (listComplex c).down_closed ht.mem_faces
        (Finset.map_subset_map.2 (Finset.erase_subset _ _)) (Finset.card_pos.1 (hcard ▸ two_pos))
    · rintro _ ⟨hu, hsub, hu3⟩
      obtain ⟨w, rfl⟩ := exists_map_eq_of_mem_faces c hu
      rw [Finset.card_map] at hu3
      rw [h w ⟨hu3, ((mem_faces_listComplex c).1 hu).2⟩ (Finset.map_subset_map.1 hsub)]
  · rintro ⟨-, s, -, hs, hs2, u, -, hu⟩ t' ht' h
    obtain rfl := Finset.eq_of_subset_of_card_le hs (hs2.trans hcard.symm).le
    refine Finset.map_injective Canon.unitVertex ?_
    have key {w} (hw : IsTriangle c w) (hle : t.erase a ⊆ w) : w.map Canon.unitVertex = u :=
      hu _ ⟨hw.mem_faces, Finset.map_subset_map.2 hle, (Finset.card_map _).trans hw.1⟩
    rw [key ht' h, key ht (Finset.erase_subset _ _)]

end Published2.Links.Pseudomanifold
