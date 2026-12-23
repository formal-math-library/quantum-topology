import Canon.Lemmas.HomflyComplexity.PaddedCode

/-!
# The words of vectors and of polynomials determine them

A vector in a basis is written as the list of its numerators and denominators, with or without
padding, and a Laurent polynomial in two variables as the sorted list of its monomials.  Both can be
recovered from these words.

* `Complexity.injective_paddedCoordinateCode`: the fixed-width word of a vector.
* `Complexity.injective_monomialCode`: the word of a polynomial.
-/

namespace Complexity

open Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- An integer is known from its absolute value and its sign. -/
theorem injective_natAbs_sign : Function.Injective fun z : ℤ => (z.natAbs, decide (z < 0)) := by
  intro z t h
  have h1 : z.natAbs = t.natAbs := congrArg Prod.fst h
  have h2 : z < 0 ↔ t < 0 := decide_eq_decide.1 (congrArg Prod.snd h)
  omega

/-- **The fixed-width word of a vector determines the vector**, whatever the width. -/
theorem injective_paddedCoordinateCode {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (β : Module.Basis (Fin n) ℚ V) (w : ℕ) : Function.Injective (paddedCoordinateCode β w) := by
  intro x y h
  have h1 : coordinateList β x = coordinateList β y := by
    refine injective_natAbs_sign.list_map ?_
    rw [← intPairs_paddedIntListCode w, ← intPairs_paddedIntListCode w]
    exact congrArg intPairs h
  have h2 : ∀ L : List (Fin n), (L.flatMap fun i => [(β.repr x i).num, ((β.repr x i).den : ℤ)]) =
      (L.flatMap fun i => [(β.repr y i).num, ((β.repr y i).den : ℤ)]) →
        ∀ i ∈ L, β.repr x i = β.repr y i := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro e
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at e
      refine List.forall_mem_cons.2 ⟨Rat.ext e.1 (by exact_mod_cast e.2.1), ih e.2.2⟩
  exact β.repr.injective (Finsupp.ext fun i => h2 _ h1 i (List.mem_finRange i))

/-- **The word of a polynomial determines the polynomial.** -/
theorem injective_monomialCode : Function.Injective monomialCode := by
  intro p q h
  let triples : LaurentPolynomial (LaurentPolynomial ℤ) → List (ℤ × ℤ × ℤ) := fun p =>
    (p.coeff.support.sort (· ≤ ·)).flatMap fun j =>
      ((p.coeff j).coeff.support.sort (· ≤ ·)).map fun i => (j, i, (p.coeff j).coeff i)
  have hlist : ∀ p, monomialList p = (triples p).flatMap fun t => [t.1, t.2.1, t.2.2] := by
    intro p
    simp only [monomialList, triples, List.flatMap_assoc, List.flatMap_map]
  have hinj : ∀ L L' : List (ℤ × ℤ × ℤ), (L.flatMap fun t => [t.1, t.2.1, t.2.2]) =
      (L'.flatMap fun t => [t.1, t.2.1, t.2.2]) → L = L' := by
    intro L
    induction L with
    | nil => rintro (_ | ⟨t, L'⟩) e <;> simp_all
    | cons t L ih =>
      rintro (_ | ⟨t', L'⟩) e
      · simp at e
      · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at e
        rw [ih L' e.2.2.2, Prod.ext e.1 (Prod.ext e.2.1 e.2.2.1)]
  have hmem : ∀ (p : LaurentPolynomial (LaurentPolynomial ℤ)) (j i c : ℤ),
      (j, i, c) ∈ triples p ↔ (p.coeff j).coeff i = c ∧ c ≠ 0 := by
    intro p j i c
    simp only [triples, List.mem_flatMap, Finset.mem_sort, List.mem_map, Finsupp.mem_support_iff,
      Prod.mk.injEq]
    refine ⟨?_, fun ⟨e, hc⟩ => ⟨j, fun h0 => hc ?_, i, e ▸ hc, rfl, rfl, e⟩⟩
    · rintro ⟨j, -, i, hi, rfl, rfl, rfl⟩
      exact ⟨rfl, hi⟩
    · rw [← e, h0]
      rfl
  have e : triples p = triples q := by
    refine hinj _ _ ((hlist p).symm.trans (Eq.trans ?_ (hlist q)))
    refine injective_natAbs_sign.list_map ?_
    rw [← intPairs_intListCode, ← intPairs_intListCode]
    exact congrArg intPairs h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_))
  by_cases hp : (p.coeff j).coeff i = 0
  · by_contra hq
    exact hq (hp.trans (((hmem p j i _).1 (e ▸ (hmem q j i _).2 ⟨rfl, fun h => hq
      (hp.trans h.symm)⟩)).1.symm.trans hp).symm)
  · exact (((hmem q j i _).1 (e ▸ (hmem p j i _).2 ⟨rfl, hp⟩)).1).symm

end Complexity
