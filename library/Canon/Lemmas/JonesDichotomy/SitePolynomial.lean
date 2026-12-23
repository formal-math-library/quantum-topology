import Canon.Lemmas.JonesApproximation.QueryWord
import Canon.Lemmas.JonesDichotomy.FullTwist
import Canon.Lemmas.JonesDichotomy.NormalForm
import Canon.Lemmas.JonesDichotomy.SitePoly
import Canon.Lemmas.JonesDichotomy.TwistPolynomial
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The braid words of a site word in the normal form

At a point `k` of the grid a site word `W` is a braid word, `JonesDichotomy.realNat k W`. In the
normal form at `z` the matrix of this braid word is a power of `z` times the matrix of
polynomials of the site word, `JonesRep.Generic.siteWordPoly`, at `X v = (z⁴) ^ k v`: the factor
is `z⁸` for each swap and `z¹²` for each turn of a full twist. The three kinds of sites are
treated one by one.

* A swap: its matrix of polynomials is by definition the normal form of its word divided by `z⁸`.
* A twist region of `2 m` letters at a generator `e` with `e² = δ e`: the letter `1 + z e` has the
  eigenvalues `1` and `-z²` on the idempotents `q = 1 - e / δ` and `p = e / δ`, the letter
  `-z² - z e` the eigenvalues `-z²` and `1` (`JonesDichotomy.smul_one_add_smul_pow`), so the
  region is `q + (z⁴) ^ m p`, resp. `p + (z⁴) ^ m q`. Without a generator at the index the letters
  are `1` and `-z²`, and the same formulas hold with `p = 0`.
* The inverse full twist of the first four strands: at a square root `A` of `z⁻¹` the twelve
  negative letters are `(-A³)⁻¹` times the matrices of the letters, and the full twist is
  diagonal in the basis of walks (`Canon/Lemmas/JonesDichotomy/FullTwist.lean`), so `m` turns are
  `z ^ (12 m)` times the diagonal matrix of `1`, `(z⁴) ^ m`, `(z⁴) ^ (3 m)` at the walks with
  the vertex `1`, `3`, `5` after four steps. The word `JonesDichotomy.fullTwistInvNat` is the
  inverse of the product of the Jucys–Murphy words at the places `3`, `2`, `1`, whose matrices
  are diagonal and so commute.

## Main statements

* `JonesRep.Generic.normWordNat_natWord`: on a braid word with letters in `Fin (n - 1)` the
  normal form with letters as numbers is `JonesRep.Generic.normWordMatrix`.
* `JonesRep.Generic.normWordNat_realNat`: the normal form of the braid word of a site word at a
  point of the grid.
* `JonesRep.Generic.degreeOf_siteWordPoly_le`: the degree in a variable of the entries of the
  matrix of polynomials of a site word is at most `JonesDichotomy.siteDeg`.
-/

namespace JonesDichotomy

/-- The number of swaps of a site word with a first site. -/
theorem swapCount_cons (s : Site) (W : List Site) :
    swapCount (s :: W) = swapCount [s] + swapCount W := by
  unfold swapCount
  rw [← List.singleton_append, List.countP_append]

/-- The number of turns of a site word with a first site. -/
theorem turnCount_cons (k : Fin 4 → ℕ) (s : Site) (W : List Site) :
    turnCount k (s :: W) = turnCount k [s] + turnCount k W := by
  unfold turnCount
  rw [← List.singleton_append, List.filter_append, List.map_append, List.sum_append]

/-- The bound of the degree of a site word with a first site. -/
theorem siteDeg_cons (v : Fin 4) (s : Site) (W : List Site) :
    siteDeg v (s :: W) = siteDeg v [s] + siteDeg v W := by
  unfold siteDeg
  rw [← List.singleton_append, List.map_append, List.sum_append]

end JonesDichotomy

namespace JonesRep.Generic

open Matrix JonesApproximation JonesDichotomy

variable {K : Type*} [Field K]

/-! ### Words with letters as numbers -/

/-- **(G3 a)** On a braid word the two normal forms agree. -/
theorem normWordNat_natWord (z : K) (r n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    normWordNat z r n ℓ (natWord w) = normWordMatrix z r n ℓ w := by
  unfold normWordNat normWordMatrix natWord
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  change normLetterNat z r n ℓ ((x.1 : ℕ), x.2) = normLetter z r n ℓ x
  unfold normLetterNat normLetter
  rw [tlOrZero_of_lt _ r n ℓ x.1.2]

/-- The normal form of a product of two words is the product of their normal forms. -/
theorem normWordNat_append (z : K) (r n ℓ : ℕ) (W W' : List (ℕ × Bool)) :
    normWordNat z r n ℓ (W ++ W') = normWordNat z r n ℓ W * normWordNat z r n ℓ W' := by
  unfold normWordNat
  rw [List.map_append, List.prod_append]

/-- The normal form of a letter repeated `m` times is the `m`-th power of its normal form. -/
theorem normWordNat_replicate (z : K) (r n ℓ m : ℕ) (x : ℕ × Bool) :
    normWordNat z r n ℓ (List.replicate m x) = normLetterNat z r n ℓ x ^ m := by
  unfold normWordNat
  rw [List.map_replicate, List.prod_replicate]

/-- The normal form of a word repeated `m` times is the `m`-th power of its normal form. -/
theorem normWordNat_flatten_replicate (z : K) (r n ℓ m : ℕ) (W : List (ℕ × Bool)) :
    normWordNat z r n ℓ (List.replicate m W).flatten = normWordNat z r n ℓ W ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, normWordNat_append, ih, pow_succ']

/-! ### Twist regions -/

/-- `e_i e_i = δ e_i` for every index `i`, the matrix being zero when there is no generator. -/
theorem tlOrZero_mul_self {δ : K} {r n : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight δ j ≠ 0) (ℓ i : ℕ) :
    tlOrZero δ r n ℓ i * tlOrZero δ r n ℓ i = δ • tlOrZero δ r n ℓ i := by
  unfold tlOrZero
  split_ifs with h
  · exact tl_mul_self hr hw _
  · rw [mul_zero, smul_zero]

/-- A twist region of `2 m` positive letters in the normal form is `q + (z⁴) ^ m p`, for the
idempotents `p = e_i / δ` and `q = 1 - p`. -/
theorem normLetterNat_true_pow {z : K} (hz0 : z ≠ 0) {r n : ℕ} (hr : n < r) (h2 : 2 < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (ℓ i m : ℕ) :
    normLetterNat z r n ℓ (i, true) ^ (2 * m) =
      1 - proj (-z - z⁻¹) r n ℓ i + (z ^ 4) ^ m • proj (-z - z⁻¹) r n ℓ i := by
  have hδ : -z - z⁻¹ ≠ 0 := by
    have h := hw 2 (by norm_num) h2
    rwa [weight_two] at h
  have h1 : normLetterNat z r n ℓ (i, true) =
      (1 : K) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) + z • tlOrZero (-z - z⁻¹) r n ℓ i := by
    unfold normLetterNat
    rw [if_pos rfl, one_smul]
  have h3 : (1 + z * (-z - z⁻¹)) ^ (2 * m) = (z ^ 4) ^ m := by
    have h4 : 1 + z * (-z - z⁻¹) = -z ^ 2 := by
      field_simp
      ring
    rw [h4, pow_mul]
    congr 1
    ring
  rw [h1, smul_one_add_smul_pow hδ (tlOrZero_mul_self hr hw ℓ i), one_pow, one_smul, h3]
  rfl

/-- A twist region of `2 m` negative letters in the normal form is `p + (z⁴) ^ m q`, for the
idempotents `p = e_i / δ` and `q = 1 - p`. -/
theorem normLetterNat_false_pow {z : K} (hz0 : z ≠ 0) {r n : ℕ} (hr : n < r) (h2 : 2 < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (ℓ i m : ℕ) :
    normLetterNat z r n ℓ (i, false) ^ (2 * m) =
      proj (-z - z⁻¹) r n ℓ i + (z ^ 4) ^ m • (1 - proj (-z - z⁻¹) r n ℓ i) := by
  have hδ : -z - z⁻¹ ≠ 0 := by
    have h := hw 2 (by norm_num) h2
    rwa [weight_two] at h
  have h1 : normLetterNat z r n ℓ (i, false) =
      (-z ^ 2) • (1 : Matrix (Path r n ℓ) (Path r n ℓ) K) +
        (-z) • tlOrZero (-z - z⁻¹) r n ℓ i := by
    unfold normLetterNat
    rw [if_neg (by simp), neg_smul, neg_smul, sub_eq_add_neg]
  have h3 : (-z ^ 2) ^ (2 * m) = (z ^ 4) ^ m := by
    rw [pow_mul]
    congr 1
    ring
  have h4 : -z ^ 2 + -z * (-z - z⁻¹) = 1 := by
    field_simp
    ring
  rw [h1, smul_one_add_smul_pow hδ (tlOrZero_mul_self hr hw ℓ i), h3, h4, one_pow, one_smul,
    add_comm]
  rfl

/-! ### The inverse full twist of four strands -/

/-- The letters of the inverse full twist `fullTwistInvNat` are those of the inverse of the
product of the Jucys–Murphy words at the places `3`, `2`, `1`. -/
theorem natWord_invRev_jmWord_append {n : ℕ} (hn : 4 ≤ n) :
    natWord (FreeGroup.invRev (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
      jmWord n 1 (by omega)))) = fullTwistInvNat :=
  rfl

/-- The product of the Jucys–Murphy words at the places `3`, `2`, `1` has the matrix of the
full twist of four strands: the matrices of the Jucys–Murphy words are diagonal. -/
theorem wordMatrix_jmWord_append (A : Kˣ) {r n : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (hn : 4 ≤ n) (ℓ : ℕ) :
    wordMatrix A r n ℓ (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
      jmWord n 1 (by omega))) = wordMatrix A r n ℓ (fullTwistWord n 4 hn) := by
  simp only [fullTwistWord, wordMatrix_append, wordMatrix_jmWord A hr hw, wordMatrix_nil,
    stepMatrix_zero (A := (A : K)) (r := r) (ℓ := ℓ) (show 1 ≤ n by omega), one_mul]
  unfold stepMatrix
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  ring

/-- The inverse of the product of the Jucys–Murphy words at the places `3`, `2`, `1` has the
matrix of the inverse of the full twist of four strands. -/
theorem wordMatrix_invRev_jmWord_append (A : Kˣ) {r n : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (hn : 4 ≤ n) (ℓ : ℕ) :
    wordMatrix A r n ℓ (FreeGroup.invRev (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
      jmWord n 1 (by omega)))) =
        wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n 4 hn)) := by
  have h1 := wordMatrix_invRev_mul (ℓ := ℓ) A hr hw
    (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++ jmWord n 1 (by omega)))
  have h2 := wordMatrix_mul_invRev (ℓ := ℓ) A hr hw (fullTwistWord n 4 hn)
  rw [wordMatrix_jmWord_append A hr hw hn] at h1
  calc wordMatrix A r n ℓ (FreeGroup.invRev (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
        jmWord n 1 (by omega))))
      = wordMatrix A r n ℓ (FreeGroup.invRev (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
          jmWord n 1 (by omega)))) * (wordMatrix A r n ℓ (fullTwistWord n 4 hn) *
            wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n 4 hn))) := by
        rw [h2, mul_one]
    _ = wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n 4 hn)) := by
        rw [← mul_assoc, h1, one_mul]

/-- **The inverse full twist in the normal form.** At `z = A⁻²` the normal form of `m` inverse
full twists of the first four strands is `z ^ (12 m)` times the diagonal matrix with the entry
`1` at the walks with the vertex `1` at the place `4`, the entry `(z⁴) ^ m` at those with the
vertex `3` there, and `((z⁴) ^ m)³` at the others. -/
theorem normWordNat_flatten_replicate_fullTwistInvNat (A : Kˣ) {r n : ℕ} (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (loop A) j ≠ 0) (hn : 4 ≤ n) (ℓ m : ℕ) :
    normWordNat (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ (List.replicate m fullTwistInvNat).flatten =
      (((A⁻¹ : Kˣ) : K) ^ 2) ^ (12 * m) • Matrix.diagonal fun P : Path r n ℓ =>
        if P.vertex 4 = 1 then (1 : K)
        else if P.vertex 4 = 3 then ((((A⁻¹ : Kˣ) : K) ^ 2) ^ 4) ^ m
        else (((((A⁻¹ : Kˣ) : K) ^ 2) ^ 4) ^ m) ^ 3 := by
  have hAB : (A : K) * (A : K)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  have hN : normWordNat (((A⁻¹ : Kˣ) : K) ^ 2) r n ℓ fullTwistInvNat =
      (A : K)⁻¹ ^ 36 • wordMatrix A r n ℓ (FreeGroup.invRev (fullTwistWord n 4 hn)) := by
    have h := wordMatrix_eq_smul_normWordMatrix A r n ℓ (FreeGroup.invRev
      (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++ jmWord n 1 (by omega))))
    have c1 : ((FreeGroup.invRev (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
        jmWord n 1 (by omega)))).countP fun x => x.2) = 0 := rfl
    have c2 : ((FreeGroup.invRev (jmWord n 3 (by omega) ++ (jmWord n 2 (by omega) ++
        jmWord n 1 (by omega)))).countP fun x => !x.2) = 12 := rfl
    have e : (A : K)⁻¹ ^ 36 * (-(A : K) ^ 3) ^ 12 = 1 := by
      have e' : ((A : K) * (A : K)⁻¹) ^ 36 = 1 := by rw [hAB, one_pow]
      linear_combination e'
    rw [c1, c2, pow_zero, one_mul, wordMatrix_invRev_jmWord_append A hr hw hn] at h
    rw [← natWord_invRev_jmWord_append hn, normWordNat_natWord, h, smul_smul, e, one_smul]
  rw [normWordNat_flatten_replicate, hN, smul_pow, ← wordMatrix_flatten_replicate,
    wordMatrix_flatten_replicate_invRev_fullTwistWord_four A hr hw hn, smul_smul,
    Units.val_inv_eq_inv_val]
  ext P Q
  by_cases hPQ : P = Q
  · subst hPQ
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have e : ((A : K) * (A : K)⁻¹) ^ (12 * m) = 1 := by rw [hAB, one_pow]
    rcases vertex_four_eq hn P with h | h | h
    · rw [h, if_pos rfl, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl]
      linear_combination ((A : K)⁻¹ ^ (24 * m)) * e
    · rw [h, if_neg (by norm_num), if_pos rfl, if_neg (by norm_num), if_neg (by norm_num),
        if_pos rfl]
      linear_combination ((A : K)⁻¹ ^ (32 * m)) * e
    · rw [h, if_neg (by norm_num), if_neg (by norm_num), if_pos rfl, if_neg (by norm_num),
        if_neg (by norm_num)]
      linear_combination ((A : K)⁻¹ ^ (48 * m)) * e
  · simp [Matrix.diagonal_apply_ne _ hPQ]

/-! ### Site words -/

/-- The normal form of the braid word of one site at the point `k`: `z⁸` for a swap and `z¹²`
for each turn of a full twist, times the matrix of polynomials of the site at
`X v = (z⁴) ^ k v`. -/
theorem normWordNat_siteNat {z : ℂ} (hz0 : z ≠ 0) {r n : ℕ} (hn : 4 ≤ n) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (ℓ : ℕ) (k : Fin 4 → ℕ) (s : Site) :
    normWordNat z r n ℓ (siteNat k s) =
      z ^ (8 * swapCount [s] + 12 * turnCount k [s]) •
        (sitePoly z r n ℓ s).map ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v) := by
  obtain ⟨kind, pos, sgn, v⟩ := s
  fin_cases kind
  · change normWordNat z r n ℓ (swapNat pos) = z ^ (8 * 1 + 12 * 0) •
      (constPoly (z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat pos))).map
        ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v)
    have hc : (constPoly (z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat pos))).map
        ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v) =
          z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat pos) := by
      ext P Q
      simp [constPoly]
    rw [hc, smul_smul, mul_zero, add_zero, mul_one, ← mul_pow, mul_inv_cancel₀ hz0, one_pow,
      one_smul]
  · change normWordNat z r n ℓ (List.replicate (2 * k v) (pos, sgn)) = z ^ (8 * 0 + 12 * 0) •
      (if sgn then constPoly (1 - proj (-z - z⁻¹) r n ℓ pos) +
          (MvPolynomial.X v : MvPolynomial (Fin 4) ℂ) • constPoly (proj (-z - z⁻¹) r n ℓ pos)
        else constPoly (proj (-z - z⁻¹) r n ℓ pos) +
          (MvPolynomial.X v : MvPolynomial (Fin 4) ℂ) •
            constPoly (1 - proj (-z - z⁻¹) r n ℓ pos)).map
        ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v)
    rw [normWordNat_replicate, mul_zero, mul_zero, add_zero, pow_zero, one_smul]
    cases sgn
    · rw [normLetterNat_false_pow hz0 hr (by omega) hw, if_neg (by simp)]
      ext P Q
      simp [constPoly]
    · rw [normLetterNat_true_pow hz0 hr (by omega) hw, if_pos rfl]
      ext P Q
      simp [constPoly]
  · change normWordNat z r n ℓ (List.replicate (k v) fullTwistInvNat).flatten =
      z ^ (8 * 0 + 12 * k v) •
        (Matrix.diagonal fun P : Path r n ℓ =>
          if P.vertex 4 = 1 then (1 : MvPolynomial (Fin 4) ℂ)
          else if P.vertex 4 = 3 then MvPolynomial.X v else MvPolynomial.X v ^ 3).map
        ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by norm_num)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hz0 (by simpa using ha.symm)
    have hA1 : ((((Units.mk0 a ha0)⁻¹)⁻¹ : ℂˣ) : ℂ) ^ 2 = z := by
      rw [inv_inv, Units.val_mk0, ha]
    have hloop : loop (Units.mk0 a ha0)⁻¹ = -z - z⁻¹ := by
      unfold loop
      rw [hA1, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, ha]
      ring
    have h := normWordNat_flatten_replicate_fullTwistInvNat (Units.mk0 a ha0)⁻¹ hr
      (by rwa [hloop]) hn ℓ (k v)
    rw [hA1] at h
    rw [h, mul_zero, zero_add, Matrix.diagonal_map (map_zero _)]
    congr 2
    funext P
    split_ifs <;> simp

/-- The matrix of polynomials of a site word with a first site. -/
theorem siteWordPoly_cons (z : ℂ) (r n ℓ : ℕ) (s : Site) (W : List Site) :
    siteWordPoly z r n ℓ (s :: W) = sitePoly z r n ℓ s * siteWordPoly z r n ℓ W := by
  unfold siteWordPoly
  rw [List.map_cons, List.prod_cons]

/-- **(G3 b)** The normal form of the braid word of a site word at the point `k` is `z⁸` for
each swap and `z¹²` for each turn of a full twist, times its matrix of polynomials at
`X v = (z⁴) ^ k v`. -/
theorem normWordNat_realNat {z : ℂ} (hz0 : z ≠ 0) {r n ℓ : ℕ} (hn : 4 ≤ n) (hr : n < r)
    (hw : ∀ j, 0 < j → j < r → weight (-z - z⁻¹) j ≠ 0) (k : Fin 4 → ℕ) (W : List Site) :
    normWordNat z r n ℓ (realNat k W) =
      z ^ (8 * swapCount W + 12 * turnCount k W) •
        (siteWordPoly z r n ℓ W).map ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v) := by
  induction W with
  | nil =>
    change (1 : Matrix (Path r n ℓ) (Path r n ℓ) ℂ) = z ^ (8 * 0 + 12 * 0) •
      (1 : Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ)).map
        ⇑(MvPolynomial.eval fun v : Fin 4 => (z ^ 4) ^ k v)
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_zero, mul_zero, add_zero, pow_zero,
      one_smul]
  | cons s W ih =>
    have e : realNat k (s :: W) = siteNat k s ++ realNat k W := List.flatMap_cons
    rw [e, normWordNat_append, ih, normWordNat_siteNat hz0 hn hr hw, siteWordPoly_cons,
      Matrix.map_mul, swapCount_cons s W, turnCount_cons k s W, smul_mul_smul_comm, ← pow_add]
    congr 2
    ring

/-! ### Degrees -/

/-- The degrees of the entries of the matrix of polynomials of a site: none for a swap, at most
one in the variable of a twist region, at most three in the variable of a full twist. -/
theorem degreeOf_sitePoly_le (z : ℂ) (r n ℓ : ℕ) (v : Fin 4) (s : Site) (P P' : Path r n ℓ) :
    (sitePoly z r n ℓ s P P').degreeOf v ≤ siteDeg v [s] := by
  obtain ⟨kind, pos, sgn, u⟩ := s
  have hX : (MvPolynomial.X u : MvPolynomial (Fin 4) ℂ).degreeOf v ≤ if u = v then 1 else 0 := by
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> simp_all
  fin_cases kind
  · change (MvPolynomial.C ((z⁻¹ ^ 8 • normWordNat z r n ℓ (swapNat pos)) P P') :
      MvPolynomial (Fin 4) ℂ).degreeOf v ≤ _
    rw [MvPolynomial.degreeOf_C]
    exact Nat.zero_le _
  · have hdeg : siteDeg v [(((1 : Fin 3), pos, sgn, u) : Site)] = if u = v then 1 else 0 := by
      simp [siteDeg]
    have hentry : ∀ M M' : Matrix (Path r n ℓ) (Path r n ℓ) ℂ,
        ((constPoly M + (MvPolynomial.X u : MvPolynomial (Fin 4) ℂ) • constPoly M') P
          P').degreeOf v ≤ if u = v then 1 else 0 := by
      intro M M'
      change (MvPolynomial.C (M P P') + MvPolynomial.X u * MvPolynomial.C (M' P P') :
        MvPolynomial (Fin 4) ℂ).degreeOf v ≤ _
      refine (MvPolynomial.degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.degreeOf_C]
        exact Nat.zero_le _
      · refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
        rw [MvPolynomial.degreeOf_C, add_zero]
        exact hX
    change ((if sgn then constPoly (1 - proj (-z - z⁻¹) r n ℓ pos) +
          (MvPolynomial.X u : MvPolynomial (Fin 4) ℂ) • constPoly (proj (-z - z⁻¹) r n ℓ pos)
        else constPoly (proj (-z - z⁻¹) r n ℓ pos) +
          (MvPolynomial.X u : MvPolynomial (Fin 4) ℂ) •
            constPoly (1 - proj (-z - z⁻¹) r n ℓ pos) :
        Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ)) P P').degreeOf v ≤
      siteDeg v [(((1 : Fin 3), pos, sgn, u) : Site)]
    rw [hdeg]
    cases sgn
    · rw [if_neg (by simp)]
      exact hentry _ _
    · rw [if_pos rfl]
      exact hentry _ _
  · have hdeg : siteDeg v [(((2 : Fin 3), pos, sgn, u) : Site)] = if u = v then 3 else 0 := by
      simp [siteDeg]
    have hX3 : ((MvPolynomial.X u : MvPolynomial (Fin 4) ℂ) ^ 3).degreeOf v ≤
        if u = v then 3 else 0 := by
      refine (MvPolynomial.degreeOf_pow_le v _ 3).trans ?_
      split_ifs at hX ⊢ <;> omega
    change ((Matrix.diagonal fun P : Path r n ℓ =>
        if P.vertex 4 = 1 then (1 : MvPolynomial (Fin 4) ℂ)
        else if P.vertex 4 = 3 then MvPolynomial.X u else MvPolynomial.X u ^ 3) P P').degreeOf v ≤
      siteDeg v [(((2 : Fin 3), pos, sgn, u) : Site)]
    rw [hdeg, Matrix.diagonal_apply]
    by_cases h1 : P = P'
    · rw [if_pos h1]
      by_cases h2 : P.vertex 4 = 1
      · rw [if_pos h2, MvPolynomial.degreeOf_one]
        exact Nat.zero_le _
      · rw [if_neg h2]
        by_cases h3 : P.vertex 4 = 3
        · rw [if_pos h3]
          exact hX.trans (by split_ifs <;> omega)
        · rw [if_neg h3]
          exact hX3
    · rw [if_neg h1, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _

/-- **(G3 c)** The degrees of the entries of the matrix of polynomials of a site word. -/
theorem degreeOf_siteWordPoly_le (z : ℂ) (r n ℓ : ℕ) (v : Fin 4) (W : List Site)
    (P P' : Path r n ℓ) :
    (siteWordPoly z r n ℓ W P P').degreeOf v ≤ siteDeg v W := by
  induction W generalizing P with
  | nil =>
    change ((1 : Matrix (Path r n ℓ) (Path r n ℓ) (MvPolynomial (Fin 4) ℂ)) P P').degreeOf v ≤ 0
    rw [Matrix.one_apply]
    split_ifs
    · rw [MvPolynomial.degreeOf_one]
    · rw [MvPolynomial.degreeOf_zero]
  | cons s W ih =>
    rw [siteWordPoly_cons, Matrix.mul_apply, siteDeg_cons]
    refine (MvPolynomial.degreeOf_sum_le v Finset.univ _).trans (Finset.sup_le fun Q _ => ?_)
    exact (MvPolynomial.degreeOf_mul_le v _ _).trans
      (add_le_add (degreeOf_sitePoly_le z r n ℓ v s P Q) (ih Q))

end JonesRep.Generic
