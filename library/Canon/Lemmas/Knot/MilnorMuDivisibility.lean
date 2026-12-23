/-
Milnor's numbers and their indeterminacy as Magnus coefficients.
-/
import Canon.Knot.MilnorMu
import Canon.Lemmas.GroupTheory.MilnorCongruence.Indeterminacy

/-!
# Milnor's numbers as Magnus coefficients

The number `μ(u j)` of a family of words is the coefficient of `u` in the expansion of the `j`-th
word, and the integers dividing `Δ(I)` are those dividing the numbers of all rotated proper
subsequences of `I`. So congruences of Magnus coefficients give the statements about `Δ` and
about `μ` modulo `Δ`.

## Main results

* `Knot.milnorMu_append_singleton`: the number as a coefficient.
* `Knot.intCast_dvd_milnorDelta_iff`: the divisors of the indeterminacy.
* `Knot.milnorDelta_eq_and_milnorMu_modEq`: equality of indeterminacies and congruence of numbers.
-/

open FreeGroup
open scoped List

namespace Knot

variable {ι : Type*}

/-- The number of `u j` is the coefficient of `u` in the expansion of the word `w j`. -/
theorem milnorMu_append_singleton (w : ι → FreeGroup ι) {u : List ι} (hu : u ≠ []) (j : ι) :
    milnorMu w (u ++ [j]) = magnusSubwordCoeff u (w j) := by
  have h2 : 2 ≤ (u ++ [j]).length := by
    have := List.length_pos_of_ne_nil hu
    simp
    omega
  rw [milnorMu, dif_pos h2]
  simp only [List.getLast_append_singleton, List.dropLast_concat, List.length_append,
    List.length_singleton, Nat.add_sub_cancel]
  rfl

/-- A number divides a gcd over a list exactly when it divides all entries. -/
theorem dvd_foldr_gcd_iff (d : ℕ) (L : List ℕ) :
    d ∣ L.foldr Nat.gcd 0 ↔ ∀ a ∈ L, d ∣ a := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.dvd_gcd_iff, ih]

/-- An integer divides the indeterminacy exactly when it divides the numbers of all rotated
proper subsequences. -/
theorem intCast_dvd_milnorDelta_iff (w : ι → FreeGroup ι) (I : List ι) (d : ℕ) :
    d ∣ milnorDelta w I ↔ DvdSubindices (d : ℤ) w I := by
  rw [milnorDelta, dvd_foldr_gcd_iff]
  constructor
  · rintro h v i ⟨h2, K, hK, hKI, hKr⟩
    have hv : v ≠ [] := by
      rintro rfl
      simp at h2
    rw [← milnorMu_append_singleton w hv i, Int.natCast_dvd]
    refine h _ (List.mem_map.2 ⟨v ++ [i], List.mem_flatMap.2 ⟨K, List.mem_filter.2
      ⟨List.mem_sublists.2 hK, ?_⟩, List.mem_cyclicPermutations_iff.2 hKr.symm⟩, rfl⟩)
    rw [decide_eq_true_iff]
    exact ⟨hKr.perm.length_eq ▸ h2, hKI⟩
  · intro h a ha
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 ha
    obtain ⟨K, hK, hKJ⟩ := List.mem_flatMap.1 hJ
    obtain ⟨hKI, hlen⟩ := List.mem_filter.1 hK
    rw [decide_eq_true_iff] at hlen
    have hr := List.mem_cyclicPermutations_iff.1 hKJ
    have h2 : 2 ≤ J.length := hr.perm.length_eq.symm ▸ hlen.1
    obtain ⟨v, i, rfl⟩ : ∃ v i, J = v ++ [i] := by
      have hne : J ≠ [] := fun h0 => by simp [h0] at h2
      exact ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    have hv : v ≠ [] := by
      rintro rfl
      simp at h2
    rw [← Int.natCast_dvd, milnorMu_append_singleton w hv i]
    exact h v i ⟨h2, K, List.mem_sublists.1 hKI, hlen.2, hr.symm⟩

/-- From the congruences of the coefficients for all moduli: the two indeterminacies are equal
and the two numbers congruent modulo them. -/
theorem milnorDelta_eq_and_milnorMu_modEq (w w' : ι → FreeGroup ι) {I : List ι}
    (hI : 2 ≤ I.length)
    (h : ∀ (d : ℤ) (u : List ι) (j : ι), I = u ++ [j] →
      (DvdSubindices d w I ↔ DvdSubindices d w' I) ∧
        (DvdSubindices d w I → d ∣ magnusSubwordCoeff u (w' j) - magnusSubwordCoeff u (w j))) :
    milnorDelta w I = milnorDelta w' I ∧
      milnorMu w I ≡ milnorMu w' I [ZMOD milnorDelta w I] := by
  obtain ⟨u, j, rfl⟩ : ∃ u j, I = u ++ [j] := by
    have hne : I ≠ [] := fun h0 => by simp [h0] at hI
    exact ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hu : u ≠ [] := by
    rintro rfl
    simp at hI
  have heq : milnorDelta w (u ++ [j]) = milnorDelta w' (u ++ [j]) := by
    apply Nat.dvd_antisymm
    · rw [intCast_dvd_milnorDelta_iff, ← (h _ u j rfl).1, ← intCast_dvd_milnorDelta_iff]
    · rw [intCast_dvd_milnorDelta_iff, (h _ u j rfl).1, ← intCast_dvd_milnorDelta_iff]
  refine ⟨heq, ?_⟩
  rw [Int.modEq_iff_dvd, milnorMu_append_singleton w hu, milnorMu_append_singleton w' hu]
  exact (h _ u j rfl).2 ((intCast_dvd_milnorDelta_iff w (u ++ [j]) _).1 dvd_rfl)

end Knot
