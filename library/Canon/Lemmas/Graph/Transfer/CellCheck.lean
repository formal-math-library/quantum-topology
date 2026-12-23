import Canon.Lemmas.Graph.Transfer.Code
import Canon.Lemmas.Graph.Transfer.Evaluate
import Canon.Lemmas.JonesDichotomy.CodeOps

/-!
# The code of a cell by evaluation

The code vectors of the cells `t b t` and `t b t b t` (`Graph.Transfer.codeVec` for one bit and
for two bits) are combinations of partitions given by lists of labels
(`Graph.Transfer.codeVec_one`, `Graph.Transfer.codeVec_two`). So the statement that a word of
letters of a cell acts on the code as a matrix (`Graph.Transfer.ActsOnCode`) follows from a
Boolean test that the kernel evaluates (`Graph.Transfer.wordCheck`):

* `Graph.Transfer.actsOnCode_one_of_wordCheck`: a word on the cell of one bit and a matrix of
  one bit;
* `Graph.Transfer.actsOnCode_diagonal_of_wordCheck`: a word on the cell of two bits and a
  diagonal matrix;
* `Graph.Transfer.actsOnCode_swap_of_wordCheck`: a word on the cell of two bits that exchanges
  the two bits.

The tests are run with coefficients in a ring with decidable equality (the rational numbers,
say), and the conclusions hold in every commutative ring that receives it. The matrices of the
code operators of a counting network commute with homomorphisms of fields
(`JonesDichotomy.map_mP`, …, `JonesDichotomy.map_gO`, `Graph.Transfer.map_oneMat`), so a table
entry computed over the rational numbers gives the entry over every field of characteristic
zero.
-/

namespace JonesDichotomy

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)

/-- A homomorphism of fields sends the matrix of `p₂` to the matrix of `p₂`. -/
theorem map_mP (δ : K) (s' s : Bool) : φ (mP δ s' s) = mP (φ δ) s' s := by
  simp only [mP, map_div₀, map_pow, apply_ite φ, map_sub, map_one]

/-- A homomorphism of fields sends the matrix of `q₂` to the matrix of `q₂`. -/
theorem map_mQ (δ : K) (s' s : Bool) : φ (mQ δ s' s) = mQ (φ δ) s' s := by
  simp only [mQ, map_sub, apply_ite φ, map_one, map_zero, map_mP]

/-- A homomorphism of fields sends the matrix of `p₁` to the matrix of `p₁`. -/
theorem map_m0 (s' s : Bool) : φ (m0 s' s) = m0 s' s := by
  simp only [m0, apply_ite φ, map_one, map_zero]

/-- A homomorphism of fields sends the matrix of a weight on the bit `false` to the matrix of
the image of the weight. -/
theorem map_mLam (ρ : K) (s' s : Bool) : φ (mLam ρ s' s) = mLam (φ ρ) s' s := by
  simp only [mLam, apply_ite φ, map_one, map_zero]

/-- A homomorphism of fields sends the matrix of `q₂ - Δ₂⁻¹ p₂` to the matrix of
`q₂ - Δ₂⁻¹ p₂`. -/
theorem map_mNeg (δ : K) (s' s : Bool) : φ (mNeg δ s' s) = mNeg (φ δ) s' s := by
  simp only [mNeg, map_sub, map_mul, map_inv₀, map_pow, map_one, map_mP, map_mQ]

/-- A homomorphism of fields sends the weights of the equality to the weights of the
equality. -/
theorem map_gE (δ : K) (a b : Bool) : φ (gE δ a b) = gE (φ δ) a b := by
  simp only [gE, apply_ite φ, map_div₀, map_inv₀, map_sub, map_pow, map_one, map_zero]

/-- A homomorphism of fields sends the weights of the disjunction to the weights of the
disjunction. -/
theorem map_gO (δ : K) (a b : Bool) : φ (gO δ a b) = gO (φ δ) a b := by
  simp only [gO, apply_ite φ, map_div₀, map_inv₀, map_sub, map_pow, map_one, map_zero]

end JonesDichotomy

namespace Graph.Transfer

open Finsupp JonesDichotomy

/-! ### The matrices of the code operators of one bit -/

/-- The matrices of the six kinds of code operators of one bit at the loop value `δ`, in the
order of `JonesDichotomy.opMatrix`: `p₂`, `q₂`, `p₁`, the weight `δ² - 1` on `false`, the weight
`1 - (δ² - 1)⁻¹` on `false`, and `q₂ - (δ² - 1)⁻¹ p₂`. -/
def oneMat {K : Type*} [Field K] (δ : K) : Fin 6 → Bool → Bool → K :=
  ![mP δ, mQ δ, m0, mLam (δ ^ 2 - 1), mLam (1 - (δ ^ 2 - 1)⁻¹), mNeg δ]

/-- A homomorphism of fields sends the matrices of the code operators of one bit to the
matrices of the code operators of one bit. -/
theorem map_oneMat {K L : Type*} [Field K] [Field L] (φ : K →+* L) (δ : K) (k : Fin 6)
    (a b : Bool) : φ (oneMat δ k a b) = oneMat (φ δ) k a b := by
  fin_cases k
  · exact map_mP φ δ a b
  · exact map_mQ φ δ a b
  · exact map_m0 φ a b
  · change φ (mLam (δ ^ 2 - 1) a b) = mLam (φ δ ^ 2 - 1) a b
    rw [map_mLam, map_sub, map_pow, map_one]
  · change φ (mLam (1 - (δ ^ 2 - 1)⁻¹) a b) = mLam (1 - (φ δ ^ 2 - 1)⁻¹) a b
    rw [map_mLam, map_sub, map_inv₀, map_sub, map_pow, map_one]
  · exact map_mNeg φ δ a b

/-! ### The code states of the two cells as lists of labels -/

/-- The labels of the code state of the cell `t b t`: the two teeth have the label `0`, and
the bit has the label `0` when it is in (`false`) and the label `1` when it is out. -/
def bitLabels (t : Bool) : List ℕ := [0, if t then 1 else 0, 0]

/-- The labels of the code state of the cell `t b t b t`: the three teeth have the label `0`,
and a bit has the label `0` when it is in (`false`) and the number of its site when it is
out. -/
def pairLabels (t₁ t₂ : Bool) : List ℕ := [0, if t₁ then 1 else 0, 0, if t₂ then 3 else 0, 0]

/-- The code state of the cell `t b t` is the partition of its list of labels. -/
theorem codeState_one (t : Fin 1 → Bool) : codeState 1 t = labelSetoid 3 (bitLabels (t 0)) := by
  ext x y
  rw [codeState, blockSetoid_apply, labelSetoid_apply]
  simp only [codeSet, Set.mem_ofPred_eq]
  revert t x y
  decide

/-- The code state of the cell `t b t b t` is the partition of its list of labels. -/
theorem codeState_two (t : Fin 2 → Bool) :
    codeState 2 t = labelSetoid 5 (pairLabels (t 0) (t 1)) := by
  ext x y
  rw [codeState, blockSetoid_apply, labelSetoid_apply]
  simp only [codeSet, Set.mem_ofPred_eq]
  revert t x y
  decide

/-! ### The code vectors of the two cells as lists of terms -/

section Terms

variable (R : Type*) [CommRing R]

/-- The terms of the code vector of the cell `t b t` for the bit `x`: the two code states with
the coefficients of the vector `x` of the bit. -/
def bitTerms (x : Bool) : List (List ℕ × R) :=
  [(bitLabels false, fBasis R false x), (bitLabels true, fBasis R true x)]

/-- The terms of the code vector of the cell `t b t b t` for the bits `x`, `y`: the four code
states with the products of the coefficients of the vectors `x` and `y` of the two bits. -/
def pairTerms (x y : Bool) : List (List ℕ × R) :=
  [(pairLabels false false, fBasis R false x * fBasis R false y),
    (pairLabels false true, fBasis R false x * fBasis R true y),
    (pairLabels true false, fBasis R true x * fBasis R false y),
    (pairLabels true true, fBasis R true x * fBasis R true y)]

end Terms

section Bridge

variable {R K : Type*} [CommRing R] [CommRing K]

/-- A homomorphism of rings sends the coefficients of the vectors of a bit to the coefficients
of the vectors of a bit. -/
theorem map_fBasis (φ : R →+* K) (x y : Bool) : φ (fBasis R x y) = fBasis K x y := by
  cases x <;> cases y <;> simp [fBasis]

/-- A sum over the words of one bit. -/
theorem sum_bit {M : Type*} [AddCommMonoid M] (F : (Fin 1 → Bool) → M) :
    ∑ t, F t = F ![false] + F ![true] := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  congr 1 <;> congr 1 <;> funext i <;> simp [Equiv.funUnique]

/-- A sum over the words of two bits. -/
theorem sum_pair {M : Type*} [AddCommMonoid M] (F : (Fin 2 → Bool) → M) :
    ∑ t, F t = F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool]
  simp only [finTwoArrowEquiv_symm_apply]
  abel

/-- The code vector of the cell `t b t` is the combination of its list of terms. -/
theorem codeVec_one (φ : R →+* K) (s : Fin 1 → Bool) :
    codeVec 1 s = termsVec 3 φ (bitTerms R (s 0)) := by
  rw [codeVec, sum_bit]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, codeState_one, bitTerms, termsVec_cons,
    map_fBasis, smul_single, smul_eq_mul, mul_one]
  simp [termsVec]

/-- The code vector of the cell `t b t b t` is the combination of its list of terms. -/
theorem codeVec_two (φ : R →+* K) (s : Fin 2 → Bool) :
    codeVec 2 s = termsVec 5 φ (pairTerms R (s 0) (s 1)) := by
  rw [codeVec, sum_pair]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, codeState_two,
    pairTerms, termsVec_cons, map_fBasis, map_mul, smul_single, smul_eq_mul, mul_one]
  simp [termsVec, add_assoc]

end Bridge

/-! ### The action on the code from the Boolean test -/

section Check

variable {R K : Type*} [CommRing R] [DecidableEq R] [CommRing K] {ι : Type*}

/-- **A word on the cell of one bit acts on the code as a matrix**, by the Boolean test of the
evaluator: the word sends the terms of each of the two code vectors to the terms of the
combination of code vectors that the column of the matrix `M` gives. -/
theorem actsOnCode_one_of_wordCheck (φ : R →+* K) {c d : R} {wt : ι → R × R}
    {w : List (Letter (Fin 3) ι)} (M : Bool → Bool → R)
    (h : ∀ x, wordCheck 3 c d wt w (bitTerms R x)
      (scaleTerms (M false x) (bitTerms R false) ++ scaleTerms (M true x) (bitTerms R true)) =
        true) :
    ActsOnCode (B := 1) (wordOp (φ c) (φ d) (fun x => (φ (wt x).1, φ (wt x).2)) w)
      fun s' s => φ (M (s' 0) (s 0)) := by
  intro s
  rw [codeVec_one φ s, wordOp_termsVec_eq_of_wordCheck φ (h (s 0)), termsVec_append,
    termsVec_scaleTerms, termsVec_scaleTerms, sum_bit]
  simp only [codeVec_one φ, Matrix.cons_val_zero]

/-- **A word on the cell of two bits acts on the code as a diagonal matrix**, by the Boolean
test of the evaluator: the word sends the terms of each of the four code vectors to the terms
of its multiple by the weight `G` of its two bits. -/
theorem actsOnCode_diagonal_of_wordCheck (φ : R →+* K) {c d : R} {wt : ι → R × R}
    {w : List (Letter (Fin 5) ι)} (G : Bool → Bool → R)
    (h : ∀ x y, wordCheck 5 c d wt w (pairTerms R x y) (scaleTerms (G x y) (pairTerms R x y)) =
      true) :
    ActsOnCode (B := 2) (wordOp (φ c) (φ d) (fun x => (φ (wt x).1, φ (wt x).2)) w)
      (Matrix.diagonal fun s => φ (G (s 0) (s 1))) := by
  intro s
  rw [codeVec_two φ s, wordOp_termsVec_eq_of_wordCheck φ (h (s 0) (s 1)), termsVec_scaleTerms,
    ← codeVec_two φ s, Finset.sum_eq_single s, Matrix.diagonal_apply_eq]
  · intro s' _ hs'
    rw [Matrix.diagonal_apply_ne _ hs', zero_smul]
  · exact fun h => absurd (Finset.mem_univ s) h

/-- **A word on the cell of two bits exchanges the two bits of the code**, by the Boolean test
of the evaluator: the word sends the terms of the code vector of the bits `x`, `y` to the terms
of the code vector of the bits `y`, `x`. -/
theorem actsOnCode_swap_of_wordCheck (φ : R →+* K) {c d : R} {wt : ι → R × R}
    {w : List (Letter (Fin 5) ι)}
    (h : ∀ x y, wordCheck 5 c d wt w (pairTerms R x y) (pairTerms R y x) = true) :
    ActsOnCode (B := 2) (wordOp (φ c) (φ d) (fun x => (φ (wt x).1, φ (wt x).2)) w)
      fun s' s => if s' = s ∘ Equiv.swap 0 1 then 1 else 0 := by
  intro s
  rw [codeVec_two φ s, wordOp_termsVec_eq_of_wordCheck φ (h (s 0) (s 1)),
    Finset.sum_eq_single (s ∘ Equiv.swap 0 1)]
  · beta_reduce
    rw [if_pos rfl, one_smul, codeVec_two φ, Function.comp_apply, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  · intro s' _ hs'
    beta_reduce
    rw [if_neg hs', zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

end Check

end Graph.Transfer
