import Canon.Lemmas.Graph.Transfer.CellCheck
import Canon.Lemmas.Graph.Transfer.ZeroCell

/-!
# The cell words at `q = 0` act on the code as the code operators

The table `Graph.Transfer.zeroCell` of words on the cell `t b t b t`, in the model of the
connected spanning sets of edges (`Graph.Transfer.wordOp` with the parameters `0`, `1` and the
weights `Graph.Transfer.zeroPair`), acts on the code of the cell (`Graph.Transfer.codeVec`) as
the code operators of a counting network at the loop value `2`, up to the factors
`Graph.Transfer.zeroFactor`:

* `Graph.Transfer.actsOnCode_zeroCell_bit`: the six words of one bit, on the cell `t b t`;
* `Graph.Transfer.actsOnCode_zeroCell_eq`, `Graph.Transfer.actsOnCode_zeroCell_or`: the words
  of the equality and of the disjunction of two neighbouring bits;
* `Graph.Transfer.actsOnCode_zeroCell_swap`: the word that exchanges two neighbouring bits.

Each is an evaluation over the rational numbers (`Graph.Transfer.wordCheck`), carried to a field
of characteristic zero.
-/

namespace Graph.Transfer

open JonesDichotomy

variable {K : Type*} [Field K]

/-- A homomorphism from the rational numbers sends the pairs of weights at `q = 0` to the pairs
of weights at `q = 0`. -/
theorem map_zeroPair (φ : ℚ →+* K) (c : Fin 14) :
    (φ (zeroPair ℚ c).1, φ (zeroPair ℚ c).2) = zeroPair K c := by
  fin_cases c <;> simp [zeroPair, zeroWeight]

/-- A homomorphism from the rational numbers sends the factors of the words at `q = 0` to the
factors of the words at `q = 0`. -/
theorem map_zeroFactor (φ : ℚ →+* K) (k : Fin 8) : φ (zeroFactor ℚ k) = zeroFactor K k := by
  fin_cases k <;> simp [zeroFactor]

/-- The Boolean test for the six words of one bit at `q = 0`: the word of the kind `k` sends
each code vector of the cell `t b t` to its factor times the column of the matrix of the
kind. -/
theorem wordCheck_zeroCell_bit : ∀ (k : Fin 6) (x : Bool), wordCheck 3 (0 : ℚ) 1 (zeroPair ℚ)
    ((zeroCell (k.castLE (by decide))).map (RawLetter.toLetter 3 14)) (bitTerms ℚ x)
    (scaleTerms (zeroFactor ℚ (k.castLE (by decide)) * oneMat 2 k false x) (bitTerms ℚ false) ++
      scaleTerms (zeroFactor ℚ (k.castLE (by decide)) * oneMat 2 k true x) (bitTerms ℚ true)) =
      true := by
  decide +kernel

/-- The Boolean test for the word of the equality at `q = 0`: it multiplies each code vector of
the cell `t b t b t` by its factor times the weight of the equality. -/
theorem wordCheck_zeroCell_eq : ∀ x y, wordCheck 5 (0 : ℚ) 1 (zeroPair ℚ)
    ((zeroCell 6).map (RawLetter.toLetter 5 14)) (pairTerms ℚ x y)
    (scaleTerms (zeroFactor ℚ 6 * gE 2 x y) (pairTerms ℚ x y)) = true := by
  decide +kernel

/-- The Boolean test for the word of the disjunction at `q = 0`: it multiplies each code vector
of the cell `t b t b t` by its factor times the weight of the disjunction. -/
theorem wordCheck_zeroCell_or : ∀ x y, wordCheck 5 (0 : ℚ) 1 (zeroPair ℚ)
    ((zeroCell 7).map (RawLetter.toLetter 5 14)) (pairTerms ℚ x y)
    (scaleTerms (zeroFactor ℚ 7 * gO 2 x y) (pairTerms ℚ x y)) = true := by
  decide +kernel

/-- The Boolean test for the word of the exchange at `q = 0`: it sends the code vector of the
bits `x`, `y` of the cell `t b t b t` to the code vector of the bits `y`, `x`. -/
theorem wordCheck_zeroCell_swap : ∀ x y, wordCheck 5 (0 : ℚ) 1 (zeroPair ℚ)
    ((zeroCell 8).map (RawLetter.toLetter 5 14)) (pairTerms ℚ x y) (pairTerms ℚ y x) = true := by
  decide +kernel

variable [CharZero K]

/-- **The words of one bit at `q = 0`.** On the cell `t b t`, the word of the kind `k` of the
table acts on the code as its factor times the matrix of the code operator of the kind `k` at
the loop value `2`. -/
theorem actsOnCode_zeroCell_bit (k : Fin 6) :
    ActsOnCode (B := 1)
      (wordOp (0 : K) 1 (zeroPair K)
        ((zeroCell (k.castLE (by decide))).map (RawLetter.toLetter 3 14)))
      (zeroFactor K (k.castLE (by decide)) • fun x' x => oneMat 2 k (x' 0) (x 0)) := by
  have h := actsOnCode_one_of_wordCheck (Rat.castHom K)
    (fun x' x => zeroFactor ℚ (k.castLE (by decide)) * oneMat 2 k x' x) (wordCheck_zeroCell_bit k)
  simp only [map_zero, map_one, map_zeroPair, map_mul, map_zeroFactor, map_oneMat,
    map_ofNat] at h
  exact h

/-- **The word of the equality at `q = 0`.** On the cell `t b t b t`, the word of the equality
acts on the code as its factor times the diagonal matrix of the weights of the equality at the
loop value `2`. -/
theorem actsOnCode_zeroCell_eq :
    ActsOnCode (B := 2)
      (wordOp (0 : K) 1 (zeroPair K) ((zeroCell 6).map (RawLetter.toLetter 5 14)))
      (zeroFactor K 6 • Matrix.diagonal fun x => gE 2 (x 0) (x 1)) := by
  have h := actsOnCode_diagonal_of_wordCheck (Rat.castHom K)
    (fun x y => zeroFactor ℚ 6 * gE 2 x y) wordCheck_zeroCell_eq
  simp only [map_zero, map_one, map_zeroPair, map_mul, map_zeroFactor, map_gE, map_ofNat] at h
  rw [← Matrix.diagonal_smul]
  exact h

/-- **The word of the disjunction at `q = 0`.** On the cell `t b t b t`, the word of the
disjunction acts on the code as its factor times the diagonal matrix of the weights of the
disjunction at the loop value `2`. -/
theorem actsOnCode_zeroCell_or :
    ActsOnCode (B := 2)
      (wordOp (0 : K) 1 (zeroPair K) ((zeroCell 7).map (RawLetter.toLetter 5 14)))
      (zeroFactor K 7 • Matrix.diagonal fun x => gO 2 (x 0) (x 1)) := by
  have h := actsOnCode_diagonal_of_wordCheck (Rat.castHom K)
    (fun x y => zeroFactor ℚ 7 * gO 2 x y) wordCheck_zeroCell_or
  simp only [map_zero, map_one, map_zeroPair, map_mul, map_zeroFactor, map_gO, map_ofNat] at h
  rw [← Matrix.diagonal_smul]
  exact h

/-- **The word of the exchange at `q = 0`.** On the cell `t b t b t`, the word of the exchange
sends the code vector of two bits to the code vector of the two bits exchanged. -/
theorem actsOnCode_zeroCell_swap :
    ActsOnCode (B := 2)
      (wordOp (0 : K) 1 (zeroPair K) ((zeroCell 8).map (RawLetter.toLetter 5 14)))
      fun x' x => if x' = x ∘ Equiv.swap 0 1 then 1 else 0 := by
  have h := actsOnCode_swap_of_wordCheck (Rat.castHom K) wordCheck_zeroCell_swap
  simp only [map_zero, map_one, map_zeroPair] at h
  exact h

end Graph.Transfer
