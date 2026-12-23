import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Braid.PositiveSubmonoid
import Canon.Lemmas.LawrenceKrammer.Positivity
import Canon.Lemmas.LawrenceKrammer.WordMatrix
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Faithfulness of the Lawrence–Krammer representation

This file proves that the matrix form `LawrenceKrammer.rep q t n` of the Lawrence–Krammer
representation is injective as soon as the parameters `q`, `t` are algebraically independent
over `ℤ`. The proof follows Krammer's algebraic route through positive braids.

* `exists_wordBraid_eq_σ_mul`: at `t = 0` and `0 < q < 1`, if the row `(i, i + 1)` of the matrix
  of a positive word vanishes in the coordinates `lam` of `Canon.Lemmas.LawrenceKrammer.Positivity`,
  then the braid of the word is `σ i` times the braid of a shorter positive word. So the matrices
  at `t = 0` detect which generators divide a positive braid on the left.
* `wordBraid_eq_of_wordMatrix_X_eq`: two positive words with the same matrix over `ℤ[q, t]` have
  the same braid. The first letter of one word divides the other word by the previous point; its
  matrix is then cancelled, and one concludes by induction.
* `rep_injective_of_eval₂Hom_injective`, `rep_injective`: faithfulness on the whole braid group,
  since every braid is a quotient of two positive braids.
-/

namespace LawrenceKrammer

section Ordered

variable {F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] {q : F} {n : ℕ}

/-- At `t = 0` and `0 ≤ q ≤ 1`, the matrix of a positive word maps the basis vectors into the
cone where all the forms `lamc n a b`, `a < b`, are non-negative. -/
theorem colNonneg_wordMatrix (h0 : 0 ≤ q) (h1 : q ≤ 1) (w : List (Fin (n - 1))) :
    ColNonneg q (wordMatrix q 0 w) := by
  induction w with
  | nil => exact colNonneg_one h1
  | cons i w ih =>
    rw [wordMatrix_cons]
    exact ih.genMatrix_mul h0 h1 i

/-- Detection of left divisors at `t = 0`, for words of length at most `m`: if the row
`(i, i + 1)` of the matrix of a positive word vanishes, then the braid of the word is `σ i` times
the braid of a positive word with one letter less. -/
theorem exists_wordBraid_eq_σ_mul_of_length_le (h0 : 0 < q) (h1 : q < 1) (m : ℕ) :
    ∀ (w : List (Fin (n - 1))) (i : Fin (n - 1)), w.length ≤ m →
      RowZero q (wordMatrix q 0 w) i (i + 1) →
      ∃ w' : List (Fin (n - 1)),
        wordBraid w = Braid.BraidGroup.σ i * wordBraid w' ∧ w'.length + 1 = w.length := by
  induction m with
  | zero =>
    intro w i hw hz
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    exact absurd hz (not_rowZero_one (by have := i.isLt; omega))
  | succ m ih =>
    intro w i hw hz
    cases w with
    | nil => exact absurd hz (not_rowZero_one (by have := i.isLt; omega))
    | cons s w₁ =>
      have hw₁ : w₁.length ≤ m := by simpa using hw
      rw [wordMatrix_cons] at hz
      have hN₁ := colNonneg_wordMatrix h0.le h1.le w₁
      have hcases : s = i ∨ (s.val + 2 ≤ i.val ∨ i.val + 2 ≤ s.val) ∨ s.val = i.val + 1 ∨
          i.val = s.val + 1 := by
        by_cases hsi : s = i
        · exact Or.inl hsi
        · have : s.val ≠ i.val := fun h => hsi (Fin.ext h)
          omega
      rcases hcases with rfl | hfar | hs | hi
      · exact ⟨w₁, wordBraid_cons _ _, by simp⟩
      · -- the generators `s` and `i` commute
        have hz₁ : RowZero q (wordMatrix q 0 w₁) i (i + 1) :=
          RowZero.of_genMatrix_mul_far (i := s) (by omega) (by omega) hz
        obtain ⟨w₂, hw₂, hl₂⟩ := ih w₁ i hw₁ hz₁
        refine ⟨s :: w₂, ?_, by simp [← hl₂]⟩
        have hcomm : Braid.BraidGroup.σ s * Braid.BraidGroup.σ i =
            Braid.BraidGroup.σ i * Braid.BraidGroup.σ s := by
          rcases hfar with h | h
          · exact Braid.BraidGroup.σ_comm h
          · exact Braid.BraidGroup.σ_comm' h
        rw [wordBraid_cons, hw₂, wordBraid_cons, ← mul_assoc, hcomm, mul_assoc]
      · -- `s = i + 1`
        have hz' : RowZero q (genMatrix q 0 n s * wordMatrix q 0 w₁) i s := by
          rw [hs]
          exact hz
        obtain ⟨hz₁, hz₁'⟩ := RowZero.of_genMatrix_mul_right h0 h1 hN₁ (i := s) (j := i)
          (by omega) hz'
        rw [hs] at hz₁
        obtain ⟨w₂, hw₂, hl₂⟩ := ih w₁ i hw₁ hz₁
        have hM : wordMatrix q 0 w₁ = genMatrix q 0 n i * wordMatrix q 0 w₂ := by
          rw [← wordMatrix_cons]
          exact wordMatrix_congr (by rw [hw₂, wordBraid_cons]) q 0
        rw [hM] at hz₁'
        have hz₂ : RowZero q (wordMatrix q 0 w₂) (i + 1) (s + 1) :=
          RowZero.of_genMatrix_mul_left h0 (i := i) (k := s + 1) (by omega) hz₁'
        rw [← hs] at hz₂
        obtain ⟨w₃, hw₃, hl₃⟩ := ih w₂ s (by omega) hz₂
        refine ⟨s :: i :: w₃, ?_, by simp only [List.length_cons]; omega⟩
        rw [wordBraid_cons, hw₂, hw₃, wordBraid_cons, wordBraid_cons, ← mul_assoc, ← mul_assoc,
          ← mul_assoc, ← mul_assoc, Braid.BraidGroup.σ_braid hs.symm]
      · -- `i = s + 1`
        have hz' : RowZero q (genMatrix q 0 n s * wordMatrix q 0 w₁) (s + 1) (i + 1) := by
          rw [← hi]
          exact hz
        obtain ⟨hz₁, hz₁'⟩ := RowZero.of_genMatrix_mul_left_succ h1 hN₁ (i := s) (k := i + 1)
          (by omega) hz'
        rw [← hi] at hz₁
        obtain ⟨w₂, hw₂, hl₂⟩ := ih w₁ i hw₁ hz₁
        have hM : wordMatrix q 0 w₁ = genMatrix q 0 n i * wordMatrix q 0 w₂ := by
          rw [← wordMatrix_cons]
          exact wordMatrix_congr (by rw [hw₂, wordBraid_cons]) q 0
        rw [hM] at hz₁'
        have hz₂ : RowZero q (wordMatrix q 0 w₂) s i :=
          RowZero.of_genMatrix_mul_right_succ (i := i) (j := s) (by omega) hz₁'
        rw [hi] at hz₂
        obtain ⟨w₃, hw₃, hl₃⟩ := ih w₂ s (by omega) hz₂
        refine ⟨s :: i :: w₃, ?_, by simp only [List.length_cons]; omega⟩
        rw [wordBraid_cons, hw₂, hw₃, wordBraid_cons, wordBraid_cons, ← mul_assoc, ← mul_assoc,
          ← mul_assoc, ← mul_assoc, Braid.BraidGroup.σ_braid hi.symm]

/-- Detection of left divisors at `t = 0`: if the row `(i, i + 1)` of the matrix of a positive
word vanishes, then the braid of the word is `σ i` times the braid of a positive word. -/
theorem exists_wordBraid_eq_σ_mul (h0 : 0 < q) (h1 : q < 1) {w : List (Fin (n - 1))}
    {i : Fin (n - 1)} (hz : RowZero q (wordMatrix q 0 w) i (i + 1)) :
    ∃ w' : List (Fin (n - 1)), wordBraid w = Braid.BraidGroup.σ i * wordBraid w' := by
  obtain ⟨w', hw', -⟩ := exists_wordBraid_eq_σ_mul_of_length_le h0 h1 w.length w i le_rfl hz
  exact ⟨w', hw'⟩

end Ordered

section Cancel

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Over a domain and for non-zero parameters, the matrix of a generator can be cancelled on
the left. -/
theorem genMatrix_mul_left_cancel {q t : R} (hq : q ≠ 0) (ht : t ≠ 0) (i : Fin (n - 1))
    {A B : Matrix (Pair n) (Pair n) R} (h : genMatrix q t n i * A = genMatrix q t n i * B) :
    A = B := by
  have key := congrArg (fun M => genAdjoint q t n i * M) h
  simp only [← mul_assoc, genAdjoint_mul_genMatrix, Matrix.smul_mul, Matrix.one_mul] at key
  have hc : t * q ^ 3 ≠ 0 := mul_ne_zero ht (pow_ne_zero 3 hq)
  ext a b
  have hab := congrFun (congrFun key a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at hab
  exact mul_left_cancel₀ hc hab

end Cancel

section Faithful

variable {n : ℕ}

/-- The matrix of a positive word over `ℤ[q, t]` specialises at `q = 1 / 2`, `t = 0` to its
matrix over `ℚ` with these parameters. -/
theorem wordMatrix_X_map_half (w : List (Fin (n - 1))) :
    (wordMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) w).map
        (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![1 / 2, 0]) = wordMatrix (1 / 2 : ℚ) 0 w := by
  rw [wordMatrix_map, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
  rfl

/-- Two positive words with the same matrix over the polynomial ring `ℤ[q, t]` represent the
same braid. -/
theorem wordBraid_eq_of_wordMatrix_X_eq :
    ∀ w w' : List (Fin (n - 1)),
      wordMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) w =
        wordMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) w' →
      wordBraid w = wordBraid w' := by
  have hq0 : (0 : ℚ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℚ) < 1 := by norm_num
  intro w
  induction w with
  | nil =>
    intro w' h
    cases w' with
    | nil => rfl
    | cons s w'' =>
      exfalso
      have h' := congrArg
        (fun M => M.map (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![1 / 2, 0])) h
      simp only [wordMatrix_X_map_half] at h'
      rw [wordMatrix_nil, wordMatrix_cons] at h'
      have hz := rowZero_genMatrix_mul_self (q := (1 / 2 : ℚ)) (wordMatrix (1 / 2 : ℚ) 0 w'') s
      rw [← h'] at hz
      exact not_rowZero_one (by have := s.isLt; omega) hz
  | cons s w₁ ih =>
    intro w' h
    have h' := congrArg
      (fun M => M.map (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![1 / 2, 0])) h
    simp only [wordMatrix_X_map_half] at h'
    rw [wordMatrix_cons] at h'
    have hz := rowZero_genMatrix_mul_self (q := (1 / 2 : ℚ)) (wordMatrix (1 / 2 : ℚ) 0 w₁) s
    rw [h'] at hz
    obtain ⟨w₂, hw₂⟩ := exists_wordBraid_eq_σ_mul hq0 hq1 hz
    have hw' : wordBraid w' = wordBraid (s :: w₂) := by rw [hw₂, wordBraid_cons]
    rw [wordMatrix_X_congr hw', wordMatrix_cons, wordMatrix_cons] at h
    have h₁ := genMatrix_mul_left_cancel (MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin 2))
      (MvPolynomial.X_ne_zero (R := ℤ) (1 : Fin 2)) s h
    rw [wordBraid_cons, ih w₂ h₁, hw₂]

variable {R : Type*} [CommRing R]

/-- If the parameters `q` and `t` satisfy no polynomial relation with integer coefficients, that
is, if evaluation of integer polynomials in two variables at `(q, t)` is injective, then two
positive words whose braids have the same image under the Lawrence–Krammer representation
represent the same braid. -/
theorem wordBraid_eq_of_rep_eq (q t : Rˣ)
    (h : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom R) ![(q : R), (t : R)]))
    {w w' : List (Fin (n - 1))} (hw : rep q t n (wordBraid w) = rep q t n (wordBraid w')) :
    wordBraid w = wordBraid w' := by
  apply wordBraid_eq_of_wordMatrix_X_eq
  have key := congrArg Units.val hw
  rw [rep_wordBraid, rep_wordBraid] at key
  have hmap : ∀ v : List (Fin (n - 1)),
      (wordMatrix (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) v).map
        (MvPolynomial.eval₂Hom (Int.castRingHom R) ![(q : R), (t : R)]) =
          wordMatrix (q : R) (t : R) v := by
    intro v
    rw [wordMatrix_map, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    rfl
  rw [← hmap w, ← hmap w'] at key
  exact Matrix.map_injective h key

/-- Faithfulness of the Lawrence–Krammer representation, for parameters at which the evaluation
of integer polynomials in two variables is injective. -/
theorem rep_injective_of_eval₂Hom_injective (q t : Rˣ)
    (h : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom R) ![(q : R), (t : R)]))
    (n : ℕ) : Function.Injective (rep q t n) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨k, hk⟩ := Braid.exists_garside_pow_mul_mem g
  obtain ⟨w, hw⟩ := Braid.mem_positiveSubmonoid_iff_exists_list.1 hk
  obtain ⟨z, hz⟩ := Braid.mem_positiveSubmonoid_iff_exists_list.1
    (Submonoid.pow_mem _ (Braid.garside_mem_positiveSubmonoid n) k)
  have hrep : rep q t n (wordBraid w) = rep q t n (wordBraid z) := by
    rw [wordBraid, ← hw, wordBraid, ← hz, map_mul, hg, mul_one]
  have hwz := wordBraid_eq_of_rep_eq q t h hrep
  rw [wordBraid, ← hw, wordBraid, ← hz] at hwz
  exact mul_left_cancel (hwz.trans (mul_one _).symm)

/-- **Faithfulness of the Lawrence–Krammer representation.** Over a commutative ring `R` and
for units `q`, `t` of `R` that are algebraically independent over `ℤ`, the Lawrence–Krammer
representation of the braid group on `n` strands is injective. -/
theorem rep_injective (q t : Rˣ) (h : AlgebraicIndependent ℤ ![(q : R), (t : R)]) (n : ℕ) :
    Function.Injective (rep q t n) := by
  apply rep_injective_of_eval₂Hom_injective
  intro a b hab
  apply h
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.aeval_eq_eval₂Hom, algebraMap_int_eq]
  exact hab

end Faithful

end LawrenceKrammer
