/-
Derivations of the algebra of words of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra
import Mathlib.Tactic.Abel

/-!
# Derivations of the algebra of words

The values of the maps and of the derivations of the algebra of words on the classes and on the
letters, the signed Leibniz rule, and two identities that need a check on the letters alone: a map
respects the differentials, and a differential squares to zero.

## Main results

* `KnotContact.wordDer_mul`: the signed Leibniz rule.
* `KnotContact.wordHom_comp_wordDer`: maps of differential algebras.
* `KnotContact.wordDer_wordDer`: differentials.
-/

noncomputable section

namespace KnotContact

variable {R : Type} [CommRing R] {X Y : Type}

/-- A property of the classes and the letters that passes to products and to linear combinations
holds for all elements of the algebra of words. -/
theorem WordAlgebra.induction {motive : WordAlgebra R X → Prop}
    (inl : ∀ γ : Multiplicative (ℤ × ℤ), motive (MonoidAlgebra.of R _ (Monoid.Coprod.inl γ)))
    (letter : ∀ x : X, motive (MonoidAlgebra.of R _ (chordLetter x)))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (r : R) a, motive a → motive (r • a)) (a : WordAlgebra R X) : motive a := by
  refine MonoidAlgebra.induction_on a (fun w => ?_) add smul
  induction w using Monoid.Coprod.induction_on with
  | inl γ => exact inl γ
  | inr v =>
    induction v using FreeMonoid.recOn with
    | one => simpa using inl 1
    | of_mul x v hv =>
      rw [map_mul, map_mul]
      exact mul _ _ (letter x) hv
  | mul v w hv hw =>
    rw [map_mul]
    exact mul _ _ hv hw

/-- A map of algebras of words keeps the classes. -/
theorem wordHom_inl (f : X → WordAlgebra R Y) (γ : Multiplicative (ℤ × ℤ)) :
    wordHom f (MonoidAlgebra.of R _ (Monoid.Coprod.inl γ)) =
      MonoidAlgebra.of R _ (Monoid.Coprod.inl γ) := by
  simp [wordHom]

/-- The value of a map of algebras of words on a letter. -/
theorem wordHom_chordLetter (f : X → WordAlgebra R Y) (x : X) :
    wordHom f (MonoidAlgebra.of R _ (chordLetter x)) = f x := by
  simp [wordHom, chordLetter]

/-- The parity automorphism keeps the classes. -/
theorem wordParity_inl (deg : X → ℕ) (γ : Multiplicative (ℤ × ℤ)) :
    wordParity deg (MonoidAlgebra.of R _ (Monoid.Coprod.inl γ)) =
      MonoidAlgebra.of R _ (Monoid.Coprod.inl γ) :=
  wordHom_inl _ γ

/-- The parity of a letter. -/
theorem wordParity_chordLetter (deg : X → ℕ) (x : X) :
    wordParity deg (MonoidAlgebra.of R _ (chordLetter x)) =
      (-1 : R) ^ deg x • MonoidAlgebra.of R _ (chordLetter x) :=
  wordHom_chordLetter _ x

/-- A derivation is zero on the classes. -/
theorem wordDer_inl (deg : X → ℕ) (d : X → WordAlgebra R X) (γ : Multiplicative (ℤ × ℤ)) :
    wordDer deg d (MonoidAlgebra.of R _ (Monoid.Coprod.inl γ)) = 0 := by
  simp [wordDer]

/-- The value of a derivation on a letter. -/
theorem wordDer_chordLetter (deg : X → ℕ) (d : X → WordAlgebra R X) (x : X) :
    wordDer deg d (MonoidAlgebra.of R _ (chordLetter x)) = d x := by
  simp [wordDer, chordLetter]

/-- A derivation is the upper right entry of an algebra map into triangular matrices. -/
private theorem exists_triangular (deg : X → ℕ) (d : X → WordAlgebra R X) :
    ∃ T : WordAlgebra R X →ₐ[R] Matrix (Fin 2) (Fin 2) (WordAlgebra R X), ∀ a,
      T a = !![wordParity deg a, wordDer deg d a; 0, a] := by
  let T := MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) (WordAlgebra R X)) (ChordWord X)
    (Monoid.Coprod.lift
      (((Matrix.scalar (Fin 2)).toMonoidHom.comp (MonoidAlgebra.of R (ChordWord X))).comp
        Monoid.Coprod.inl)
      (FreeMonoid.lift fun x =>
        !![(-1 : R) ^ deg x • MonoidAlgebra.of R _ (chordLetter x), d x;
          0, MonoidAlgebra.of R _ (chordLetter x)]))
  have hl (γ) : T (MonoidAlgebra.of R _ (Monoid.Coprod.inl γ)) =
      Matrix.scalar (Fin 2) (MonoidAlgebra.of R _ (Monoid.Coprod.inl γ)) := by
    simp [T]
  have hc (x) : T (MonoidAlgebra.of R _ (chordLetter x)) =
      !![(-1 : R) ^ deg x • MonoidAlgebra.of R _ (chordLetter x), d x;
        0, MonoidAlgebra.of R _ (chordLetter x)] := by
    simp [T, chordLetter]
  have h (a) : T a 0 0 = wordParity deg a ∧ T a 1 0 = 0 ∧ T a 1 1 = a := by
    induction a using WordAlgebra.induction with
    | inl γ => rw [hl, wordParity_inl]; simp
    | letter x => rw [hc, wordParity_chordLetter]; simp
    | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
    | add a b ha hb => simp [ha, hb]
    | smul r a ha => simp [ha]
  refine ⟨T, fun a => ?_⟩
  rw [Matrix.eta_fin_two (T a), (h a).1, (h a).2.1, (h a).2.2]
  rfl

/-- The signed Leibniz rule. -/
theorem wordDer_mul (deg : X → ℕ) (d : X → WordAlgebra R X) (a b : WordAlgebra R X) :
    wordDer deg d (a * b) = wordParity deg a * wordDer deg d b + wordDer deg d a * b := by
  obtain ⟨T, hT⟩ := exists_triangular deg d
  have h := congrFun (congrFun (map_mul T a b) 0) 1
  simpa [hT, Matrix.mul_apply, Fin.sum_univ_two] using h

/-- A map that respects parities commutes with the derivations once it does so on the letters. -/
theorem wordHom_comp_wordDer {deg : X → ℕ} {deg' : Y → ℕ} {d : X → WordAlgebra R X}
    {d' : Y → WordAlgebra R Y} {f : X → WordAlgebra R Y}
    (hpar : ∀ x, wordParity deg' (f x) = (-1 : R) ^ deg x • f x)
    (h : ∀ x, wordDer deg' d' (f x) = wordHom f (d x)) (a : WordAlgebra R X) :
    wordDer deg' d' (wordHom f a) = wordHom f (wordDer deg d a) := by
  have hp (a) : wordParity deg' (wordHom f a) = wordHom f (wordParity deg a) := by
    induction a using WordAlgebra.induction with
    | inl γ => simp only [wordParity_inl, wordHom_inl]
    | letter x => simp only [wordHom_chordLetter, wordParity_chordLetter, map_smul, hpar]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
    | smul r a ha => simp only [map_smul, ha]
  induction a using WordAlgebra.induction with
  | inl γ => simp only [wordHom_inl, wordDer_inl, map_zero]
  | letter x => simp only [wordHom_chordLetter, wordDer_chordLetter, h]
  | mul a b ha hb => simp only [map_mul, wordDer_mul, ha, hb, hp, map_add]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- The parity automorphism is an involution. -/
theorem wordParity_wordParity (deg : X → ℕ) (a : WordAlgebra R X) :
    wordParity deg (wordParity deg a) = a := by
  induction a using WordAlgebra.induction with
  | inl γ => simp only [wordParity_inl]
  | letter x =>
    rw [wordParity_chordLetter, map_smul, wordParity_chordLetter, smul_smul, ← mul_pow]
    simp
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r a ha => simp only [map_smul, ha]

/-- A derivation with odd values squares to zero once it does so on the letters. -/
theorem wordDer_wordDer {deg : X → ℕ} {d : X → WordAlgebra R X}
    (hpar : ∀ x, wordParity deg (d x) = -((-1 : R) ^ deg x • d x))
    (h : ∀ x, wordDer deg d (d x) = 0) (a : WordAlgebra R X) :
    wordDer deg d (wordDer deg d a) = 0 := by
  have hp (a) : wordParity deg (wordDer deg d a) = -wordDer deg d (wordParity deg a) := by
    induction a using WordAlgebra.induction with
    | inl γ => simp only [wordParity_inl, wordDer_inl, map_zero, neg_zero]
    | letter x => simp only [wordParity_chordLetter, wordDer_chordLetter, map_smul, hpar]
    | mul a b ha hb =>
      simp only [map_mul, wordDer_mul, ha, hb, wordParity_wordParity, map_add, mul_neg, neg_mul,
        neg_add]
    | add a b ha hb => simp only [map_add, ha, hb, neg_add]
    | smul r a ha => simp only [map_smul, ha, smul_neg]
  induction a using WordAlgebra.induction with
  | inl γ => simp only [wordDer_inl, map_zero]
  | letter x => simp only [wordDer_chordLetter, h]
  | mul a b ha hb =>
    simp only [wordDer_mul, map_add, ha, hb, hp, wordParity_wordParity, mul_zero, zero_mul,
      zero_add, add_zero, neg_mul]
    abel
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | smul r a ha => simp only [map_smul, ha, smul_zero]

end KnotContact

end
