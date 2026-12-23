import Canon.Lemmas.SharedLemmas.Separations.DimoduleAssociator
import Canon.Lemmas.FurtherTheory.StrandClosure
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnknotSign

/-!
# The value of the unknot is not trivial

The series `ν` of a Drinfeld associator begins with `1` and has a term of degree two: two chords on
a strand one above the other, less two that cross. It does not vanish among Jacobi diagrams.

## Main results

* `Supplements.component_two_nu`: the term of degree two.
* `Supplements.completedChordsToJacobi_nu_ne`: `ν` is not `1` among Jacobi diagrams.
-/

open FiniteTypeFoundations FiniteTypeFoundations.LMOExamples Jacobi StrandChord

noncomputable section

namespace Supplements

/-- The term of degree two of `ν` for `Φ = 1 + c [t₀₁, t₁₂] + ⋯`. -/
theorem component_two_nu {Φ : CompletedChordAlgebra ℚ (Fin 3)} {c : ℚ}
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1)
    (h1 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 Φ = 0)
    (h2 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2 Φ =
      c • commutatorTerm.1) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 2 (nu Φ) =
      -(c • crossMinusSide.1) := by
  have hz : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 2
      (QTangleDecomposition.zigzag.compositeValue Φ) = c • crossMinusSide.1 := by
    have hp : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2 probe =
        commutatorTerm.1 := by
      rw [probe, map_add, GradedCompletion.component_one, if_neg (by decide), zero_add,
        GradedCompletion.component_ofHomogeneous_self]
    have hs := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 2)
      compositeValue_zigzag_probe
    rw [map_add, GradedCompletion.component_one, if_neg (by decide), zero_add,
      GradedCompletion.component_ofHomogeneous_self, FurtherTheory.compositeValue_zigzag,
      CompletedChordAlgebra.component_glue, hp] at hs
    rw [FurtherTheory.compositeValue_zigzag, CompletedChordAlgebra.component_glue, h2, map_smul, hs]
  have h := congrArg (GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 1)) 2)
    (QTangleDecomposition.nu_mul_zigzag Φ h0)
  rw [GradedCompletion.component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    GradedCompletion.component_one, if_neg (by decide)] at h
  simp only [Nat.sub_zero, Nat.sub_self, hz, QTangleDecomposition.component_zero_nu Φ h0,
    QTangleDecomposition.component_one_nu Φ h0 h1,
    QTangleDecomposition.component_zero_compositeValue _ Φ h0, one_mul, mul_one, zero_mul,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The bubble is not zero. -/
theorem bubbleValue_ne_zero : bubbleValue ≠ 0 := fun h => by
  have h' := crossEval_pairing_bubbleValue 1
  rw [h] at h'
  simp at h'

/-- **The value of the unknot is not trivial**: for a Drinfeld associator, `ν` is not `1` among the
Jacobi diagrams on a strand. -/
theorem completedChordsToJacobi_nu_ne {φ : GradedCompletion (FreeAlgebra.gradedPart ℚ (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) :
    completedChordsToJacobi ℚ (fun _ : Fin 1 => false) (nu (associatorOfSeries ℚ φ)) ≠
      completedChordsToJacobi ℚ (fun _ => false) 1 := by
  have hc : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) d
      (associatorOfSeries ℚ φ) = FreeAlgebra.lift ℚ
        ![ChordAlgebra.of ℚ (Fin 3) (Diagram.chord 0 1), ChordAlgebra.of ℚ _ (Diagram.chord 1 2)]
        (GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 2)) d φ) := fun d => by
    unfold associatorOfSeries CompletedChordAlgebra.evalChords
    rw [GradedCompletion.component_map]
    congr 2
    funext i
    fin_cases i <;> simp
  have h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0
      (associatorOfSeries ℚ φ) = 1 :=
    CompletedChordAlgebra.component_zero_evalChords ℚ 1 hφ.groupLike.component_zero
  have h1 := hc 1
  rw [Associator.component_one_eq_zero hφ.pentagon hφ.groupLike, map_zero] at h1
  have h2 := hc 2
  rw [SharedLemmas.component_two_of_isDrinfeldAssociator hφ, map_smul, map_sub, map_mul, map_mul,
    FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at h2
  have h2' : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 2
      (associatorOfSeries ℚ φ) = (24⁻¹ : ℚ) • commutatorTerm.1 :=
    h2.trans (congrArg _ (congrArg₂ _ (map_mul _ _ _).symm (map_mul _ _ _).symm))
  intro h
  have h3 := congrArg (fun x => openTwo (Fin 1) (x.1 2)) h
  simp only [completedChordsToJacobi_apply] at h3
  rw [component_two_nu h0 h1 h2', GradedCompletion.component_one, if_neg (by decide), map_zero,
    map_zero, map_neg, map_smul, map_neg, map_smul, neg_eq_zero,
    smul_eq_zero_iff_right (by norm_num), ← mul_one crossMinusSide.1, openTwo_crossMinusSide_mul,
    smul_eq_zero_iff_right (by norm_num),
    ← pow_zero (ChordAlgebra.of ℚ (Fin 1) (Diagram.chord 0 0)), strutPart_chord_pow, pow_zero,
    one_mul] at h3
  exact bubbleValue_ne_zero h3

end Supplements

end
