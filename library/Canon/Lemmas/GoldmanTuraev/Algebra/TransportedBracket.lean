/-
The bracket of gap formulas under a transported exponential expansion.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.FieldTransport
import Canon.Lemmas.GoldmanTuraev.Bridge.Bracket
import Canon.Lemmas.GoldmanTuraev.Centre.Duflo
import Canon.Lemmas.GoldmanTuraev.Gap.BracketFormula

/-!
# The bracket under a transported exponential expansion

For `F = exp u` the transported exponential expansion sends a class of the free group to the class
of `F⁻¹` of its value in exponential coordinates.  If `F` sends the sum of the letters to the
logarithm of the product, it carries Goldman's bracket to minus the necklace bracket.

## Main definitions

* `GoldmanTuraev.transClass u`: the map of classes.

## Main results

* `GoldmanTuraev.linearCombination_classBracket`: the bracket is minus the necklace bracket.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The class of `exp (-u)` applied to the exponential expansion. -/
def transClass (u : Fin n → Ass K (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) → CyclicSeries K (Fin n) :=
  Quotient.lift (fun g => Ass.cyclicClass (tanExp (-u) (thetaExp g))) fun _ _ h =>
    cyclicClass_tanExp_congr _ (congrArg (expClass (K := K)) (ConjClasses.mk_eq_mk_iff_isConj.2 h))

theorem transClass_mk (u : Fin n → Ass K (Fin n)) (g : FreeGroup (Fin n)) :
    transClass u (ConjClasses.mk g) = Ass.cyclicClass (tanExp (-u) (thetaExp g)) :=
  rfl

/-- **The transported bracket.** -/
theorem linearCombination_classBracket {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, Ass.coeff [] (u k) = 0) (hX : tanExp u (∑ i, Ass.gen i) = bchList n)
    (x y : ConjClasses (FreeGroup (Fin n))) :
    Finsupp.linearCombination K (transClass u) (Gap.classBracket K x y) =
      (-necklaceBracket) (transClass u x) (transClass u y) := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep x
  obtain ⟨h, rfl⟩ := Quotient.exists_rep y
  obtain ⟨w, rfl⟩ := Quot.exists_rep g
  obtain ⟨v, rfl⟩ := Quot.exists_rep h
  change Finsupp.linearCombination K (transClass u)
      (Gap.classBracket K (Gap.wordClass w) (Gap.wordClass v)) =
    -necklaceBracket (transClass u (Gap.wordClass w)) (transClass u (Gap.wordClass v))
  rw [Gap.classBracket_wordClass, Gap.wordClass, Gap.wordClass, transClass_mk, transClass_mk]
  set G := Gap.bracket K w v
  let lift : ConjClasses (FreeGroup (Fin n)) → Ass K (Fin n) := fun c => thetaExp (Quotient.out c)
  have hc : ∀ c, expClass (K := K) c = Ass.cyclicClass (lift c) := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have ht : ∀ c, transClass u c = Ass.cyclicClass (tanExp (-u) (lift c)) := fun c => by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  have e1 : Finsupp.linearCombination K (expClass (K := K)) G =
      Ass.cyclicClass (Finsupp.linearCombination K lift G) := by
    simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, hc]
  have e2 : Finsupp.linearCombination K (transClass u) G =
      Ass.cyclicClass (tanExp (-u) (Finsupp.linearCombination K lift G)) := by
    simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_smul, ht]
  rw [e2, cyclicClass_tanExp_congr (-u) (g := -tupleDer (fieldTuple
      (thetaExp (FreeGroup.mk w))) (thetaExp (FreeGroup.mk v))) ?_, map_neg, map_neg,
    cyclicClass_tanExp_tupleDer_fieldTuple hu hX]
  rw [← e1, linearCombination_bracket, map_neg, forgetExtra_tupleDer_extend]
  rfl

end GoldmanTuraev

end
