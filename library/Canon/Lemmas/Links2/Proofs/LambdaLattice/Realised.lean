/-
The λ-lattices of commuting squares that are realised by subfactors.
-/
import Canon.Lemmas.SmallIndexSubfactors.StandardInvariantClass
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Published2.LambdaLattice.Realised
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# Realised tracial λ-lattices

The library asks three things of a subfactor that realises a tracial λ-lattice: it is extremal, its
index is the square of the modulus, and the λ-lattice is its standard invariant. The first two follow
from the third, so a tracial λ-lattice is realised exactly when its λ-lattice of conditional
expectations is.

## Main results

* `Published2.Links.RealisedLattice.isRealised_iff`: the two notions agree.
-/

namespace Published2.Links.RealisedLattice

universe u

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A subfactor whose standard invariant is a tracial λ-lattice is extremal. -/
private theorem isExtremal {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : VonNeumannAlgebra H} {L : LambdaLattice 𝔄}
    (h : Subfactor.IsStandardInvariant P Q L.toCommutingSquareLattice) :
    Subfactor.IsExtremal P Q := by
  obtain ⟨-, _, _, _, _, _, _, _, _, hT, φ, hφ, hφe, hφR, -⟩ := h
  exact Subfactor.Tower.isExtremal_of_matching hT φ hφ hφe
    (Subfactor.Tower.tr_eq_of_realises_toCommutingSquareLattice hT φ hφR)

/-- A tracial λ-lattice is the standard invariant of an extremal subfactor, of index the square of
its modulus, exactly when the λ-lattice of its conditional expectations is realised by a
subfactor. -/
theorem isRealised_iff (L : LambdaLattice 𝔄) :
    SmallIndexSubfactors.IsRealised.{u} L ↔
      Published2.LambdaLattice.IsRealised.{0, u} L.toCommutingSquareLattice := by
  constructor
  · rintro ⟨K, _, _, _, P, Q, -, -, hL⟩
    exact ⟨K, _, _, _, P, Q, hL⟩
  · rintro ⟨K, _, _, _, P, Q, hL⟩
    exact ⟨K, _, _, _, P, Q, isExtremal hL, SmallIndexSubfactors.jonesIndex_eq_modulus_sq hL, hL⟩

end Published2.Links.RealisedLattice
