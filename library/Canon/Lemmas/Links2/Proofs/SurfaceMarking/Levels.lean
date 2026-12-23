/-
The subsurfaces that support moves and relations of markings, and the levels of the tower.
-/
import Canon.Published2.TeichmullerTower
import Canon.Surface.MarkingComplex

/-!
# Subsurfaces that support moves and relations

In the complex of markings of a surface a move is supported in a subsurface of one of three types,
and a relation in one of nine types.  The types of the moves are the stable types of level at most
one.  The types of the relations are the stable types of level at most two and the four unstable
types.

## Main results

* `Published2.Links.SurfaceMarking.isMovePiece_iff`: the subsurfaces that support a move.
* `Published2.Links.SurfaceMarking.isRelationPiece_iff`: those that support a relation.
-/

namespace Published2.Links.SurfaceMarking

open Surface TeichmullerTower

variable {S : Type*} [TopologicalSpace S] {U : Set S}

/-- **Subsurfaces that support a move** are those of level at most one in the Teichmüller tower. -/
theorem isMovePiece_iff : Marking.IsMovePiece U ↔ HasLevelLE U 1 := by
  constructor
  · rintro (h | h | h)
    exacts [⟨0, 3, by omega, by omega, h⟩, ⟨0, 4, by omega, by omega, h⟩,
      ⟨1, 1, by omega, by omega, h⟩]
  · rintro ⟨g, n, h1, h2, h⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        g = 0 ∧ n = 3 ∨ g = 0 ∧ n = 4 ∨ g = 1 ∧ n = 1 := by omega
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]

/-- **Subsurfaces that support a relation** are those of level at most two in the Teichmüller tower
and those of the unstable types: the spheres with at most two punctures and the torus. -/
theorem isRelationPiece_iff : Marking.IsRelationPiece U ↔
    HasLevelLE U 2 ∨ (∃ b ≤ 2, IsOfType U 0 0 b) ∨ IsOfType U 1 0 0 := by
  constructor
  · rintro (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · rcases le_or_gt b 2 with h2 | h2
      · exact .inr (.inl ⟨b, h2, h⟩)
      · exact .inl ⟨0, b, by omega, by omega, h⟩
    · rcases b.eq_zero_or_pos with rfl | h0
      · exact .inr (.inr h)
      · exact .inl ⟨1, b, by omega, by omega, h⟩
  · rintro (⟨g, n, h1, h2, h⟩ | ⟨b, hb, h⟩ | h)
    · obtain ⟨rfl, hn⟩ | ⟨rfl, hn⟩ : g = 0 ∧ n ≤ 5 ∨ g = 1 ∧ n ≤ 2 := by omega
      exacts [.inl ⟨n, hn, h⟩, .inr ⟨n, hn, h⟩]
    · exact .inl ⟨b, by omega, h⟩
    · exact .inr ⟨0, by omega, h⟩

end Published2.Links.SurfaceMarking
