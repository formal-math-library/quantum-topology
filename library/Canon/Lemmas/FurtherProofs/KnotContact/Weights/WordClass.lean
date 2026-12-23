/-
The words and exponents of discs as words of classes and letters.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Words with an exponent

The word of a disc on a conormal torus has classes of the torus and chords as letters, and a power of
the class `U` of the fibre sphere, which commutes with them.

## Main definitions

* `KnotContact.wordClass X`: classes in `ℤ³` as such words.

## Main results

* `KnotContact.arcWord_wordClass`: the word of a disc, and words put into it.
-/

open Multiplicative (ofAdd toAdd)

noncomputable section

namespace KnotContact

/-- The exponents of `λ`, `μ` and `U` as a word with a power of `U`. -/
def wordClass (X : Type) : Multiplicative (Fin 3 → ℤ) →* ChordWord X × Multiplicative ℤ where
  toFun n := (Monoid.Coprod.inl (ofAdd (toAdd n 0, toAdd n 1)), ofAdd (toAdd n 2))
  map_one' := Prod.ext (map_one _) rfl
  map_mul' m n := Prod.ext (map_mul Monoid.Coprod.inl (ofAdd (toAdd m 0, toAdd m 1))
    (ofAdd (toAdd n 0, toAdd n 1))) rfl

/-- Words with powers of `U` put between classes. -/
theorem arcWord_wordClass {X : Type} {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ) (v : Fin k → ChordWord X)
    (m : Fin k → ℤ) : arcWord (wordClass X) A (fun i => (v i, ofAdd (m i))) =
      (substWord (fun j => ofAdd (A j 0, A j 1)) v, ofAdd (∑ j, A j 2 + ∑ i, m i)) := by
  refine Prod.ext ?_ ?_
  · rw [arcWord, substWord, Prod.fst_mul, ← MonoidHom.coe_fst, map_list_prod, List.map_ofFn]
    rfl
  · rw [arcWord, Prod.snd_mul, ← MonoidHom.coe_snd, map_list_prod, List.map_ofFn, List.prod_ofFn]
    refine toAdd.injective ?_
    rw [toAdd_mul, toAdd_prod, Fin.sum_univ_succ]
    simp [wordClass, Finset.sum_add_distrib]
    ring

/-- The class of the fibre sphere commutes with all words. -/
theorem commute_wordClass {X : Type} (n : ℤ) (w : ChordWord X × Multiplicative ℤ) :
    Commute (wordClass X (ofAdd ![0, 0, n])) w := by
  refine Prod.ext ?_ (mul_comm _ _)
  have : (wordClass X (ofAdd ![0, 0, n])).1 = 1 := map_one Monoid.Coprod.inl
  rw [Prod.fst_mul, Prod.fst_mul, this, one_mul, mul_one]

end KnotContact
