/-
The algebra of words of discs with commuting coefficients.
-/
import Canon.Lemmas.NgDGA.Graded
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Derivation

/-!
# Words with commuting coefficients

When the classes of the torus are made scalars, the algebra of words becomes a free algebra on the
letters.  The derivations and the maps of the algebra of words become those of the free algebra.

## Main definitions

* `KnotContact.wordFree`: the map to the free algebra.

## Main results

* `KnotContact.wordFree_wordDer`, `KnotContact.wordFree_wordHom`: it respects derivations and maps.
-/

noncomputable section

namespace KnotContact

variable {R S X Y : Type} [CommRing R] [CommRing S]

/-- The algebra of words with the classes made scalars by `t` and the coefficients read by `φ`. -/
def wordFree (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S) :
    WordAlgebra R X →+* FreeAlgebra S X :=
  MonoidAlgebra.liftNCRingHom ((algebraMap S (FreeAlgebra S X)).comp φ)
    (Monoid.Coprod.lift ((algebraMap S (FreeAlgebra S X)).toMonoidHom.comp t)
      (FreeMonoid.lift (FreeAlgebra.ι S)))
    fun x _ => Algebra.commute_algebraMap_left (φ x) _

/-- The classes become scalars. -/
theorem wordFree_inl (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S)
    (γ : Multiplicative (ℤ × ℤ)) :
    wordFree φ t (MonoidAlgebra.of R (ChordWord X) (Monoid.Coprod.inl γ)) =
      algebraMap S (FreeAlgebra S X) (t γ) := by
  simp [wordFree]

/-- The letters stay letters. -/
theorem wordFree_chordLetter (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S) (x : X) :
    wordFree φ t (MonoidAlgebra.of R _ (chordLetter x)) = FreeAlgebra.ι S x := by
  simp [wordFree, chordLetter]

/-- Multiples by scalars. -/
theorem wordFree_smul (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S) (r : R)
    (a : WordAlgebra R X) : wordFree φ t (r • a) = φ r • wordFree φ t a := by
  rw [Algebra.smul_def (φ r)]
  exact MonoidAlgebra.liftNC_smul ((algebraMap S (FreeAlgebra S X)).comp φ) _ r a

/-- The word of a disc becomes a multiple of the product of its letters. -/
theorem wordFree_alternatingWord (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S) (r : R) {m : ℕ}
    (β : Fin (m + 1) → Multiplicative (ℤ × ℤ)) (b : Fin m → X) :
    wordFree φ t (r • MonoidAlgebra.of R _ (alternatingWord β b)) =
      (φ r * ∏ j, t (β j)) • (List.ofFn fun i => FreeAlgebra.ι S (b i)).prod := by
  rw [wordFree_smul, ← smul_smul]
  congr 1
  induction m with
  | zero => simp [alternatingWord, wordFree, Algebra.algebraMap_eq_smul_one]
  | succ m ih =>
    have h : alternatingWord β b = Monoid.Coprod.inl (β 0) *
        (chordLetter (b 0) * alternatingWord (Fin.tail β) (Fin.tail b)) := by
      simp only [alternatingWord, List.ofFn_succ, List.prod_cons, mul_assoc]
      rfl
    rw [h, map_mul, map_mul, map_mul, map_mul, ih, wordFree_inl, wordFree_chordLetter,
      Fin.prod_univ_succ fun j => t (β j), List.ofFn_succ, List.prod_cons, ← smul_smul,
      ← Algebra.smul_def, mul_smul_comm]
    rfl

/-- Derivations become derivations of the free algebra. -/
theorem wordFree_wordDer (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S) (deg : X → ℕ)
    (d : X → WordAlgebra R X) (a : WordAlgebra R X) :
    wordFree φ t (wordDer deg d a) =
      NgDGA.signedDer deg (fun x => wordFree φ t (d x)) (wordFree φ t a) := by
  have hp (a) : wordFree φ t (wordParity deg a) = NgDGA.parity S deg (wordFree φ t a) := by
    induction a using WordAlgebra.induction with
    | inl γ => simp only [wordParity_inl, wordFree_inl, AlgHom.commutes]
    | letter x =>
      simp only [wordParity_chordLetter, wordFree_chordLetter, wordFree_smul, map_pow, map_neg,
        map_one, NgDGA.parity_ι]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [wordFree_smul, map_smul, ha]
  induction a using WordAlgebra.induction with
  | inl γ => simp only [wordDer_inl, wordFree_inl, map_zero, NgDGA.signedDer_algebraMap]
  | letter x => simp only [wordDer_chordLetter, wordFree_chordLetter, NgDGA.signedDer_ι]
  | mul a b ha hb => simp only [wordDer_mul, map_mul, map_add, NgDGA.signedDer_mul, ha, hb, hp]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, wordFree_smul, ha]

/-- Maps become maps of free algebras. -/
theorem wordFree_wordHom (φ : R →+* S) (t : Multiplicative (ℤ × ℤ) →* S)
    (f : X → WordAlgebra R Y) (a : WordAlgebra R X) :
    wordFree φ t (wordHom f a) =
      FreeAlgebra.lift S (fun x => wordFree φ t (f x)) (wordFree φ t a) := by
  induction a using WordAlgebra.induction with
  | inl γ => simp only [wordHom_inl, wordFree_inl, AlgHom.commutes]
  | letter x => simp only [wordHom_chordLetter, wordFree_chordLetter, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, wordFree_smul, ha]

end KnotContact

end
