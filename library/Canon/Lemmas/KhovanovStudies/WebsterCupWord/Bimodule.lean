/-
The bimodule of a coevaluation along two words with the same box.
-/
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Congruence
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Fundamental

/-!
# The bimodule of a coevaluation along two words with the same box

Two words whose sequences at the left label of a cap have the same entries with strands give the
same labels of the cap and the same bimodule of the coevaluation in every block, hence the same
two bimodules of a cup and a cap. For the fundamental colours of `𝔰𝔩₃` these are the two reduced
words of the longest element.

## Main results

* `KhovanovStudies.WebsterCupWord.coevaluationBimodule_heq_of_strandEntries`: equal entries with
  strands give one bimodule.
* `KhovanovStudies.WebsterCupWord.coevaluationBimodule_heq_sl3`: so the bimodule of a fundamental
  colour of `𝔰𝔩₃` does not depend on the reduced word.
-/

universe u v

namespace KhovanovStudies.WebsterCupWord

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

omit [Fintype I] in
/-- **Equal boxes give the same bimodule of the coevaluation.** -/
theorem coevaluationBimodule_heq_of_boxData {w w' : List I}
    (h : capBox C Q lamPlus j w = capBox C Q lamPlus j w')
    (hs : boxShift C w (lamPlus j.castSucc) = boxShift C w' (lamPlus j.castSucc))
    (ν : Multiset I) :
    capContent C w lamPlus j = capContent C w' lamPlus j ∧
      HEq (coevaluationBimodule C Q D w lamPlus j ν)
        (coevaluationBimodule C Q D w' lamPlus j ν) := by
  refine ⟨congrArg PSigma.fst h, ?_⟩
  have key : ∀ {S S' : RelationData Q lamPlus j}, S = S' → ∀ {σ σ' : ℤ}, σ = σ' →
      HEq (quotientBimodule C Q D S σ ν) (quotientBimodule C Q D S' σ' ν) := by
    rintro S S' rfl σ σ' rfl
    rfl
  exact key (relationData_congr h) (by rw [hs])

omit [Fintype I] in
/-- **Words whose sequences have the same entries with strands give the same bimodule of the
coevaluation.** -/
theorem coevaluationBimodule_heq_of_strandEntries {w w' : List I}
    (h : strandEntries (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)) =
      strandEntries (extremalSequence C w' fun i => (lamPlus j.castSucc i : ℤ)))
    (ν : Multiset I) :
    capContent C w lamPlus j = capContent C w' lamPlus j ∧
      HEq (coevaluationBimodule C Q D w lamPlus j ν)
        (coevaluationBimodule C Q D w' lamPlus j ν) :=
  coevaluationBimodule_heq_of_boxData (boxData_congr _ h) (boxShift_congr h) ν

/-- **The bimodule of the coevaluation of a fundamental colour of `𝔰𝔩₃` does not depend on the
reduced word of the longest element**, in any block and beside any other red strands. -/
theorem coevaluationBimodule_heq_sl3 {P : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    [Fact (IsParameterPolynomials (CartanDatum.typeA 2) P)] {ls : Fin (l + 2) → Fin 2 → ℕ}
    {w w' : List (Fin 2)} (hmu : ls j.castSucc = ![1, 0] ∨ ls j.castSucc = ![0, 1])
    (hw : (CartanDatum.typeA 2).IsLongestWord w) (hw' : (CartanDatum.typeA 2).IsLongestWord w')
    (ν : Multiset (Fin 2)) :
    capContent (CartanDatum.typeA 2) w ls j = capContent (CartanDatum.typeA 2) w' ls j ∧
      HEq (coevaluationBimodule (CartanDatum.typeA 2) P D w ls j ν)
        (coevaluationBimodule (CartanDatum.typeA 2) P D w' ls j ν) :=
  coevaluationBimodule_heq_of_strandEntries (strandEntries_sl3 hmu hw hw') ν

end KhovanovStudies.WebsterCupWord
