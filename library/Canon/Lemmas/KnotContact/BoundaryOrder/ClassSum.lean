/-
Sums over the classes of discs, and words along the real line.
-/
import Canon.KnotContact.ConormalDGA

/-!
# Sums over classes of discs

* `KnotContact.ConeDisc.word`: the word of the negative chords along the real line.
* `KnotContact.IsSumOverClasses`: a sum over classes of discs of sign, weight and word.
-/

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

noncomputable section

/-- The product of the generators of a list of chords, in its order. -/
def chordWord {n : ℕ} (c : Fin n → ReebChord K) : FreeAlgebra Coefficient (ReebChord K) :=
  (List.ofFn fun i => FreeAlgebra.ι Coefficient (c i)).prod

/-- The word of the negative chords of a disc along the real line. -/
def ConeDisc.word (D : ConeDisc K J) : FreeAlgebra Coefficient (ReebChord K) :=
  chordWord D.negative

/-- `x` is the sum over the classes of the `counted` discs of sign, weight and word: there are
finitely many classes for the relation `same`, one disc `D i` is taken from each, and `value`
gives each disc of a class the sign and the exponents of the weight of the class.  So, where a
disc has one sign and weight and a class one word, the sum does not depend on the discs taken. -/
def IsSumOverClasses {Disc A : Type*} [Semiring A] [Algebra Coefficient A]
    (counted : Disc → Prop) (same : Disc → Disc → Prop)
    (value : Disc → ℤˣ → (Fin 3 → ℤ) → Prop) (word : Disc → A) (x : A) : Prop :=
  ∃ (n : ℕ) (D : Fin n → Disc) (σ : Fin n → ℤˣ) (m : Fin n → Fin 3 → ℤ),
    (∀ i, counted (D i) ∧ value (D i) (σ i) (m i)) ∧
    (∀ i j, same (D i) (D j) → i = j) ∧
    (∀ E, counted E → ∃ i, same (D i) E ∧ value E (σ i) (m i)) ∧
    x = ∑ i,
      (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (m i)) ((σ i : ℤ)) : Coefficient) •
        word (D i)

end

end KnotContact
