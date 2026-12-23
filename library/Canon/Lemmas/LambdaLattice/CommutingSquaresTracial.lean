import Canon.Lemmas.LambdaLattice.CommutingSquaresModulus
import Canon.Lemmas.LambdaLattice.ToCommutingSquares

/-!
# Isomorphism of tracial λ-lattices and of their λ-lattices of commuting squares

Two tracial λ-lattices are isomorphic exactly when the λ-lattices of commuting squares under
them are (`LambdaLattice.isomorphic_toCommutingSquareLattice_iff`): an isomorphism of the
tracial λ-lattices intertwines the expectations that preserve the trace, and an isomorphism of
star-algebras that matches the algebras and the Jones projections matches the traces.
-/

namespace LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- Two tracial λ-lattices are isomorphic exactly when their underlying λ-lattices of commuting
squares are. -/
theorem isomorphic_toCommutingSquareLattice_iff {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅} :
    L.toCommutingSquareLattice.Isomorphic L'.toCommutingSquareLattice ↔ L.Isomorphic L' := by
  constructor
  · rintro ⟨φ, h₁, h₂, -, -⟩
    exact map_eq_of_forall_mem_iff φ h₁ h₂ ▸ L.isomorphic_map φ
  · rintro ⟨φ, h₁, h₂, h₃⟩
    have hc := cond_apply_of_isomorphism φ h₁ h₃
    refine CommutingSquareLattice.isomorphic_iff.2 ⟨φ, h₁, h₂, fun i j x hx => ?_,
      fun i j x hx => ?_⟩
    · rw [L.toCommutingSquareLattice_er hx,
        L'.toCommutingSquareLattice_er ((h₁ i (j + 1) x).1 hx), hc]
    · rw [L.toCommutingSquareLattice_el hx, L'.toCommutingSquareLattice_el ((h₁ i j x).1 hx), hc]

end LambdaLattice
