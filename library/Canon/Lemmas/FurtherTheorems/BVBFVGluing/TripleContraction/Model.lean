/-
An interaction with constant coefficients on the interval that can be contracted three times.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexNeeded.Hidden
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.GraphFaces

/-!
# An interaction with a triple contraction

On the interval take seven components and the interaction

`A⁰ A¹ A² B₃ B₄ + B₀ (A¹ B₁ - A³ B₃) (A² B₂ - A⁴ B₄) A⁵ A⁶`.

It is unimodular and satisfies the classical master equation, and no more than two of its vertices
can collapse in the interior.  The two kinds of monomials can be contracted at three fields.

## Main definitions

* `FurtherTheorems.BVBFVGluing.TripleContraction.interaction`: the interaction.

## Main results

* `FurtherTheorems.BVBFVGluing.TripleContraction.satisfiesCME_interaction`
* `FurtherTheorems.BVBFVGluing.TripleContraction.isUnimodular_interaction`
* `FurtherTheorems.BVBFVGluing.TripleContraction.hiddenFacesVanishBeyondTwo_interaction`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing.TripleContraction

open BVBFV QuantisationTheory.BVBFV
open QuantisationTheory.BVBFV.TwoVertexNeeded (space data)

/-- The number of fields of a monomial: `none` is the one with `A⁰`. -/
abbrev size : Option (Fin 2 × Fin 2) → ℕ
  | none => 5
  | some _ => 7

/-- The fields of the monomials. -/
def letters : (t : Option (Fin 2 × Fin 2)) → Fin (size t) → Fin 7 ⊕ Fin 7
  | none => ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 3, Sum.inr 4]
  | some z =>
    let i : Fin 7 := if z.1 = 0 then 1 else 3
    let j : Fin 7 := if z.2 = 0 then 2 else 4
    ![Sum.inr 0, Sum.inl i, Sum.inr i, Sum.inl j, Sum.inr j, Sum.inl 5, Sum.inl 6]

/-- The signs of the monomials. -/
def sign : Option (Fin 2 × Fin 2) → ℤ
  | none => 1
  | some z => (-1) ^ ((z.1 : ℕ) + z.2)

/-- The interaction `A⁰ A¹ A² B₃ B₄ + B₀ (A¹ B₁ - A³ B₃) (A² B₂ - A⁴ B₄) A⁵ A⁶`. -/
abbrev interaction : Interaction 0 space.M (Fin 7) where
  Monomial := Option (Fin 2 × Fin 2)
  arity := size
  field := letters
  coeffDegree _ := 0
  coeff t := constantForm (sign t)
  degree_eq := by decide
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

set_option synthInstance.maxSize 4000 in
/-- A contraction of two monomials leaves a common field. -/
theorem exists_common_field : ∀ (s t : Option (Fin 2 × Fin 2)) (a : Fin (size s))
    (b : Fin (size t)), letters t b = (letters s a).swap → (letters s a).isLeft →
      ∃ p, p ≠ a ∧ ∃ r, r ≠ b ∧ letters t r = letters s p := by
  decide +kernel

/-- **The classical master equation holds.** -/
theorem satisfiesCME_interaction : interaction.SatisfiesCME := by
  refine satisfiesCME_of_common_field fun i s t a b ha hb => ?_
  obtain ⟨p, hp, r, hr, e⟩ := exists_common_field s t a b
    (by rw [show letters s a = Sum.inl i from ha]; exact hb)
    (by rw [show letters s a = Sum.inl i from ha]; rfl)
  refine Or.inr ⟨p, r, hp, hr, e, ?_⟩
  rcases interaction.field s p with i | i
  · exact odd_one
  · exact ⟨-1, rfl⟩

/-- The monomial with the other index at one of its pairs, for a loop at the first pair there and
for one at the second pair there. -/
def exchange : (Σ t : Option (Fin 2 × Fin 2), Fin (size t) × Fin (size t)) →
    Σ t : Option (Fin 2 × Fin 2), Fin (size t) × Fin (size t)
  | ⟨none, ab⟩ => ⟨none, ab⟩
  | ⟨some z, ab⟩ => ⟨some (if ab.1.1 = 1 then (1 - z.1, z.2) else (z.1, 1 - z.2)), ab⟩

/-- It changes the fields of the loop and the sign alone. -/
theorem exchange_data : ∀ (z : Fin 2 × Fin 2) (a b : Fin 7),
    letters (some z) b = (letters (some z) a).swap → (letters (some z) a).isLeft →
      ∃ z', exchange ⟨some z, (a, b)⟩ = ⟨some z', (a, b)⟩ ∧ z' ≠ z ∧
        sign (some z') = -sign (some z) ∧
        (∃ i, letters (some z') a = Sum.inl i ∧ letters (some z') b = Sum.inr i) ∧
        ∀ p, p ≠ a ∧ p ≠ b → letters (some z') p = letters (some z) p := by
  decide +kernel

/-- The monomial with `A⁰` has no loop. -/
theorem letters_none_ne_swap : ∀ a b : Fin 5, letters none b ≠ (letters none a).swap := by
  decide +kernel

/-- **The interaction is unimodular.** -/
theorem isUnimodular_interaction : interaction.IsUnimodular := by
  refine isUnimodular_of_involution exchange (by decide +kernel) ?_
  rintro ⟨_ | z, a, b⟩ i ha hb
  · exact absurd (hb.trans (congrArg Sum.swap ha).symm) (letters_none_ne_swap a b)
  obtain ⟨z', hz', hne, hsign, ⟨i', hloop⟩, hfield⟩ := exchange_data z a b
    (hb.trans (congrArg Sum.swap ha).symm) ((congrArg Sum.isLeft ha).trans rfl)
  refine ⟨fun h => hne (Option.some_injective _ (congrArg Sigma.fst (hz'.symm.trans h))),
    fun w x q v => ?_⟩
  have hcoeff : ∀ t, wedgeValue [interaction.coeffAt t x] v =
      sign t * wedgeValue ([] : List (HomForm (EuclideanSpace ℝ (Fin (0 + 1))))) v :=
    fun t => wedgeValue_cons_scalar _ [] v
  rw [hz']
  exact loopTerm_add_eq_zero w v ⟨ha, hb⟩ hloop hfield rfl
    (by rw [hcoeff, hcoeff, hsign, Int.cast_neg, neg_mul])

/-- **No more than two vertices collapse in the interior.** -/
theorem hiddenFacesVanishBeyondTwo_interaction : HiddenFacesVanishBeyondTwo interaction data :=
  hiddenFacesVanishBeyondTwo_of_integral fun _ _ hx τ Q _ _ v =>
    TwoVertexNeeded.hiddenFaceIntegral_succ_eq_zero (fun _ _ _ _ _ => rfl) τ Q hx v

end FurtherTheorems.BVBFVGluing.TripleContraction

end
