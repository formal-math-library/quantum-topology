import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.RankOneWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.WeightTwists

/-!
# The weight of a shifted perverse sheaf

Webster and Williamson construct weight filtrations from those of the terms of a complex of perverse
sheaves (page 13), and say that the successive quotients are "pure of the right degrees".  For a
shifted perverse sheaf they are not: a shift changes the weight, but not the number of the piece.

## Main results

* `FurtherNotions.WebsterWilliamson.not_isPure_zero_shift`
-/

open CategoryTheory Limits WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {Fq : Type} [Field Fq] [Fintype Fq] {F : Type} [Field F] [Algebra Fq F] [IsAlgClosure Fq F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- **The numbers of the term by term construction are not the weights.**  Page 13 says that its
successive quotients are "pure of the right degrees".  But let `P` be a perverse sheaf, not zero and
pure of weight `0`, on the stack of a closed braid, and let `K = P[-1]`.  Then the construction gives
the graded piece `K` the number `0`, and `K` is pure of the weight `-1` only. -/
theorem not_isPure_zero_shift {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {P : Adic.RationalComplex (braidStack w Fq) F E} (hP : ¬ IsZero P) (hp : Adic.IsPerverse P)
    (h : Adic.IsPure 0 P) : Adic.IsPure (-1) (P⟦(-1 : ℤ)⟧) ∧ ¬ Adic.IsPure 0 (P⟦(-1 : ℤ)⟧) := by
  have h₁ : Adic.IsPure (-1) (P⟦(-1 : ℤ)⟧) :=
    ⟨zero_add (-1 : ℤ) ▸ (Adic.hasWeight_shift (-1)).1 h.1,
      zero_add (-1 : ℤ) ▸ (Adic.hasWeight_shift (-1)).2 h.2⟩
  refine ⟨h₁, fun h₂ ↦ absurd (le_of_hasWeightGE (mt (fun hz ↦ ?_) hP) (d := 1) ?_ h₂.2 h₁.1)
    (by lia)⟩
  · exact ((shiftFunctor _ (1 : ℤ)).map_isZero hz).of_iso (shiftNegShift P (1 : ℤ)).symm
  · exact Adic.IsPerverse.prop_of_iso (shiftNegShift P (1 : ℤ)).symm hp

end FurtherNotions.WebsterWilliamson
