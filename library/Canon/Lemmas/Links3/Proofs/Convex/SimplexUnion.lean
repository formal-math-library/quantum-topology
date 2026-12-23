import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Published3.Convex.SimplexUnion

/-!
# Polyhedra of bounded size

The polyhedra of space that the proofs count by their simplices are the official ones.

## Main result

* `Published3.Links.SimplexUnion.isPolyhedronWith_iff`
-/

open LowDimensionalTopology.Tower

namespace Published3.Links.SimplexUnion

/-- **Polyhedra of bounded size.** A set of space is a union of at most `t` tetrahedra for the
proofs exactly when it is a polyhedron made of at most `t` simplices of dimension three. -/
theorem isPolyhedronWith_iff {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))} :
    IsPolyhedronWith t X ↔ IsPolyhedronOfSize 3 t X := by
  constructor
  · rintro ⟨s, hs, T, rfl⟩
    refine ⟨Set.range fun i => convexHull ℝ (Set.range (T i)), ?_, ?_, (Set.sUnion_range _).symm⟩
    · rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simpa using hs
    · rintro _ ⟨i, rfl⟩
      exact ⟨T i, rfl⟩
  · rintro ⟨S, hS, hT, rfl⟩
    have hfin : S.Finite := Set.finite_of_encard_le_coe hS
    have := hfin.to_subtype
    choose v hv using hT
    let e := Finite.equivFin S
    refine ⟨Nat.card S, ?_, fun i => v (e.symm i) (e.symm i).2, ?_⟩
    · rwa [← Nat.cast_le (α := ℕ∞), Nat.card_coe_set_eq, hfin.cast_ncard_eq]
    · rw [Set.sUnion_eq_iUnion, ← e.symm.surjective.iUnion_comp]
      exact Set.iUnion_congr fun i => hv _ _

end Published3.Links.SimplexUnion
