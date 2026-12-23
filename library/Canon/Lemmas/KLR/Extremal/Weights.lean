import Canon.Lemmas.FloerLinks.Webster.BoxVectors
import Canon.Lemmas.FloerLinks.Webster.WeightLines

/-!
# The weights along an extremal sequence

The letters of the extremal sequence of a reduced word at a dominant weight `λ` lead from `λ` to its
image under the word. No monomial in `V(λ)` has the weight above this image in the direction of a
simple root that lengthens the word.

## Main results

* `KLR.Extremal.extremalSequence_concat`: the sequence of a longer word.
* `KLR.Extremal.weightCoords_letters`: the weight.
* `KLR.Extremal.monomialVector_concat_eq_zero`: the monomials that vanish.
-/

namespace KLR.Extremal

open QuantumGroup KLR.CupCap FloerLinks.Webster

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The extremal sequence of a longer word. -/
theorem extremalSequence_concat (w : List I) (i : I) (x : I → ℤ) :
    extremalSequence C (w ++ [i]) x =
      extremalSequence C w x ++ [(i, (C.weightWord w.reverse x i).toNat)] := by
  induction w generalizing x with
  | nil => rfl
  | cons j w ih =>
    simp only [List.cons_append, extremalSequence, ih, List.reverse_cons,
      CartanDatum.weightWord_append, CartanDatum.weightWord_cons, CartanDatum.weightWord_nil]

variable [Fintype I]

/-- More letters of one kind lower the weight by multiples of a simple root. -/
theorem weightCoords_add_single (ν : I →₀ ℕ) (i : I) (m : ℕ) :
    weightCoords C n (ν + Finsupp.single i m) = weightCoords C n ν - m • C.simpleRoot i := by
  classical
  funext j
  rw [Pi.sub_apply, weightCoords_apply, weightCoords_apply, Finsupp.sum_add_index' (by simp)
    (by intros; push_cast; ring), Finsupp.sum_single_index (by simp), ← sub_sub]
  simp [CartanDatum.simpleRoot]

/-- The weight in terms of the pairing. -/
theorem weightCoords_mul_pairing (L : List I) (i : I) :
    weightCoords C n (LusztigFree.weight L) i * C.pairing i i =
      n i * C.pairing i i - 2 * ((L : Multiset I).map fun j => C.pairing j i).sum := by
  induction L with
  | nil => simp [LusztigFree.weight, weightCoords_apply]
  | cons j L ih =>
    have h : LusztigFree.weight (j :: L) = LusztigFree.weight L + Finsupp.single j 1 :=
      (List.sum_cons ..).trans (add_comm _ _)
    rw [h, weightCoords_add_single, Pi.sub_apply, sub_mul, ih, ← Multiset.cons_coe,
      Multiset.map_cons, Multiset.sum_cons]
    simp only [one_smul, CartanDatum.simpleRoot]
    have h1 := C.symm i j
    rw [CartanPairing.pairing_self]
    simp only [CartanDatum.pairing]
    linear_combination -2 * h1

variable [DecidableEq I] {C} (hC : C.IsFiniteType) {w : List I} {i : I}
include hC

/-- The image of a dominant weight has a sign. -/
theorem weightWord_nonneg (hw : C.IsReducedWord (w ++ [i])) :
    0 ≤ C.weightWord w.reverse (fun j => (n j : ℤ)) i := by
  have hred := CartanDatum.IsReducedWord.reverse C hw
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hred
  have h := (IntegrableModule.RootForm.extremalVector_cons C n hC hred).2.1
  rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr] at h

/-- **The weight after an extremal sequence.** -/
theorem weightCoords_letters (hw : C.IsReducedWord w) :
    weightCoords C n (LusztigFree.weight (letters (extremalSequence C w fun j => (n j : ℤ)))) =
      C.weightWord w.reverse fun j => (n j : ℤ) := by
  induction w using List.reverseRecOn with
  | nil =>
    funext j
    simp [extremalSequence, letters, LusztigFree.weight, weightCoords_apply,
      CartanDatum.weightWord_nil]
  | append_singleton w i ih =>
    have h := Int.toNat_of_nonneg (weightWord_nonneg n hC hw)
    obtain ⟨m, hm⟩ : ∃ m, m = (C.weightWord w.reverse (fun j => (n j : ℤ)) i).toNat := ⟨_, rfl⟩
    have h1 : LusztigFree.weight (letters (extremalSequence C (w ++ [i]) fun j => (n j : ℤ))) =
        LusztigFree.weight (letters (extremalSequence C w fun j => (n j : ℤ))) +
          Finsupp.single i m := by
      rw [extremalSequence_concat, letters_append, ← hm]
      simp [LusztigFree.weight, letters]
    rw [h1, weightCoords_add_single, ih (CartanDatum.IsReducedWord.of_append_left C hw),
      List.reverse_append, List.reverse_singleton, List.singleton_append,
      CartanDatum.weightWord_cons, CartanDatum.simpleReflection, ← h, ← hm, natCast_zsmul]

/-- **The monomials that vanish**: those that end in a letter that lengthens the word. -/
theorem monomialVector_concat_eq_zero (hw : C.IsReducedWord (w ++ [i])) {L : List I}
    (hL : (L ++ [i]).Perm (letters (extremalSequence C w fun j => (n j : ℤ)))) :
    monomialVector C n (L ++ [i]) = 0 := by
  have hred := CartanDatum.IsReducedWord.reverse C hw
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hred
  have h := IntegrableModule.RootForm.prod_map_opF_vector_mem_weightSpace C n L.reverse
  rw [← monomialVector_eq_prod] at h
  rw [monomialVector_concat, eq_zero_of_add_single C n hC hred ?_ h, map_zero]
  rw [← weightCoords_letters n hC (CartanDatum.IsReducedWord.of_append_left C hw),
    ← weight_eq_of_perm hL, weight_eq_of_perm (List.reverse_perm L)]
  simp [LusztigFree.weight]

end KLR.Extremal
