import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.BoxData
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The strands of a cap with the label of the vector representation

The simple reflections of a reduced word of the longest element move the highest weight of the
vector representation of `𝔰𝔩_(n + 1)` through the weights of the basis vectors `0, …, n` in order.
So the strands of the box of a cap are labelled `0, …, n - 1`, whatever the word.

## Main definitions

* `FurtherTheory.WebsterCups.strandLetters`: the letters of the entries with strands.
* `FurtherTheory.WebsterCups.vectorWeight`: the weights of the vector representation.

## Main results

* `FurtherTheory.WebsterCups.strandLetters_vector`: the labels of the strands.
-/

namespace FurtherTheory.WebsterCups

open KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord

/-- The letters of the entries with strands of the sequence of a word at a weight. -/
def strandLetters {I : Type*} (C : CartanDatum I) (v : List I) (μ : I → ℤ) : List I :=
  (strandEntries (extremalSequence C v μ)).map Prod.fst

variable {n : ℕ}

/-- The weights of the vector representation: that of the basis vector `m`. -/
def vectorWeight (n m : ℕ) (i : Fin n) : ℤ :=
  if (i : ℕ) = m then 1 else if (i : ℕ) + 1 = m then -1 else 0

/-- A simple reflection moves the basis vector whose weight has the value `1`. -/
theorem simpleReflection_vectorWeight {i : Fin n} {m : ℕ}
    (h : 0 ≤ vectorWeight n m i) :
    (CartanDatum.typeA n).simpleReflection i (vectorWeight n m) =
      vectorWeight n (if (i : ℕ) = m then m + 1 else m) := by
  funext j
  simp only [CartanDatum.simpleReflection, CartanDatum.simpleRoot, CartanDatum.typeA,
    CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    vectorWeight, Fin.ext_iff] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- Along a reduced word the strands of the extremal sequence of the vector representation are
labelled in order. -/
theorem range_append_strandLetters (hC : (CartanDatum.typeA n).IsFiniteType) (lam : Fin n → ℕ) :
    ∀ (u v : List (Fin n)) (m : ℕ), m ≤ n → (CartanDatum.typeA n).IsReducedWord (u ++ v) →
      (CartanDatum.typeA n).weightWord u.reverse (fun i => (lam i : ℤ)) = vectorWeight n m →
      (∀ p ∈ extremalSequence (CartanDatum.typeA n) v (vectorWeight n m), p.2 ≤ 1) ∧
      ∃ m' ≤ n, List.range m ++ (strandLetters (CartanDatum.typeA n) v (vectorWeight n m)).map
          Fin.val = List.range m' ∧
        (CartanDatum.typeA n).weightWord (u ++ v).reverse (fun i => (lam i : ℤ)) =
          vectorWeight n m'
  | u, [], m, hm, _, h => ⟨by simp [extremalSequence], m, hm,
      by simp [strandLetters, extremalSequence], by simpa using h⟩
  | u, i :: v, m, hm, hr, h => by
    have hr' : (CartanDatum.typeA n).IsReducedWord ((u ++ [i]) ++ v) := by simpa using hr
    have h1 := CartanDatum.IsReducedWord.reverse _ (CartanDatum.IsReducedWord.of_append_left _ hr')
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at h1
    have hpos : 0 ≤ vectorWeight n m i := by
      have := (IntegrableModule.RootForm.extremalVector_cons _ lam hC h1).2.1
      rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr, ← CartanDatum.weightWord, h] at this
    have hs := simpleReflection_vectorWeight hpos
    have h2 : (CartanDatum.typeA n).weightWord (u ++ [i]).reverse (fun i => (lam i : ℤ)) =
        vectorWeight n (if (i : ℕ) = m then m + 1 else m) := by
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        CartanDatum.weightWord_cons, h, hs]
    obtain ⟨h3, m', hm', h4, h5⟩ := range_append_strandLetters hC lam (u ++ [i]) v
      (if (i : ℕ) = m then m + 1 else m) (by have := i.isLt; split_ifs <;> omega) hr' h2
    rw [← hs] at h3
    refine ⟨?_, m', hm', ?_, by simpa using h5⟩
    · rintro p (_ | ⟨_, hp⟩)
      · show (vectorWeight n m i).toNat ≤ 1
        rw [vectorWeight]
        split_ifs <;> omega
      · exact h3 p hp
    · rw [← h4]
      by_cases him : (i : ℕ) = m
      · have hv : vectorWeight n m i = 1 := if_pos him
        rw [if_pos him, List.range_succ, List.append_assoc]
        congr 1
        simp [strandLetters, strandEntries, extremalSequence, hv, hs, him]
      · have hv : vectorWeight n m i = 0 := by
          rw [vectorWeight, if_neg him] at hpos ⊢
          split_ifs at hpos ⊢ <;> omega
        rw [if_neg him]
        congr 1
        simp [strandLetters, strandEntries, extremalSequence, hv, hs, him]

/-- **The letters of the vector representation**: along every reduced word of the longest element
the strands of the extremal sequence are labelled `0, …, n - 1`. -/
theorem strandLetters_vector {w : List (Fin n)} (hw : (CartanDatum.typeA n).IsLongestWord w)
    {lam : Fin n → ℕ} (hlam : ∀ i, lam i = if (i : ℕ) = 0 then 1 else 0) :
    (∀ p ∈ extremalSequence (CartanDatum.typeA n) w fun i => (lam i : ℤ), p.2 ≤ 1) ∧
      strandLetters (CartanDatum.typeA n) w (fun i => (lam i : ℤ)) = List.finRange n := by
  have hC := CartanDatum.IsLongestWord.isFiniteType _ hw
  have h0 : (fun i => (lam i : ℤ)) = vectorWeight n 0 := by
    funext i
    rw [vectorWeight, hlam]
    split_ifs <;> simp_all
  obtain ⟨h1, m, hm, h2, h3⟩ := range_append_strandLetters hC lam [] w 0 (Nat.zero_le n) hw.1 h0
  rw [h0]
  refine ⟨h1, List.map_injective_iff.2 Fin.val_injective ?_⟩
  rcases hm.lt_or_eq with hm | rfl
  · have h4 := (IntegrableModule.RootForm.extremalVector_of_isLongestWord _ lam hC
      (CartanDatum.IsLongestWord.reverse _ hw) ⟨m, hm⟩).2.2
    rw [IntegrableModule.RootForm.extremalWeight_eq_foldr, ← CartanDatum.weightWord] at h4
    rw [List.nil_append] at h3
    rw [h3, vectorWeight, if_pos rfl] at h4
    exact absurd h4 (by norm_num)
  · simpa using h2

end FurtherTheory.WebsterCups
