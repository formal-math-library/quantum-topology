import Canon.Lemmas.Graph.Transfer.Code
import Canon.Lemmas.Graph.Transfer.NetworkWordFold
import Canon.Lemmas.Graph.Transfer.NetworkWordPlace

/-!
# The word of a counting network on the code of the row

The word of the network of a formula (`Graph.Transfer.netWord`) is made of the nine cell words
of a table, placed along the row of teeth and bits. Suppose that every cell word acts on the
code of its cell (`Graph.Transfer.ActsOnCode`) as a scalar times the matrix of its operator:
the six words of one bit on the cell `t b t`, the words of the equality and of the disjunction
on the cell `t b t b t`, and the word of the exchange, with the scalar one, as the exchange of
the two bits. Then the operator of the word of the network sends the partition with one block
to a multiple of itself, and the factor is the product of the scalars times the monomial of the
network times the number of satisfying assignments of the formula
(`Graph.Transfer.wordOp_netWord_cnfNet`).

A cell word placed at a bit acts on the code of the row as its matrix placed on the bits of the
cell (`Graph.Transfer.ActsOnCode.place`), the words of operators on bits that are not neighbours
are routed by exchanges, and the matrices of the network multiply to the count
(`Graph.Transfer.act_netWord_cnfNet`).
-/

namespace Graph.Transfer

open Finsupp JonesDichotomy JonesRep.Generic

variable {K : Type*} [Field K] {k B b r : ℕ}

/-! ### Cell matrices placed on the row -/

/-- A word of bits is another word with the bits of a cell replaced by its own exactly when the
two words agree outside the cell. -/
theorem eq_glueBits_cellBits_iff (hb : b + k ≤ B) (s' s : Fin B → Bool) :
    s' = glueBits b (cellBits hb s') s ↔
      ∀ j : Fin B, ¬(b ≤ (j : ℕ) ∧ (j : ℕ) < b + k) → s' j = s j := by
  constructor
  · intro h j hj
    rw [h, glueBits_of_not _ _ hj]
  · intro h
    funext j
    by_cases hj : b ≤ (j : ℕ) ∧ (j : ℕ) < b + k
    · have e : j = ⟨b + (⟨j - b, by omega⟩ : Fin k), by simp only; omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e, glueBits_add hb]
      rfl
    · rw [glueBits_of_not _ _ hj]
      exact h j hj

/-- Placing a multiple of a matrix of a cell gives the multiple of the placed matrix. -/
theorem placeCell_smul (hb : b + k ≤ B) (a : K) (m : Matrix (Fin k → Bool) (Fin k → Bool) K) :
    placeCell hb (a • m) = a • placeCell hb m := by
  ext s' s
  change (if s' = glueBits b (cellBits hb s') s then a • m (cellBits hb s') (cellBits hb s)
    else 0) = a • (if s' = glueBits b (cellBits hb s') s then m (cellBits hb s') (cellBits hb s)
    else 0)
  split_ifs
  · rfl
  · rw [smul_zero]

/-- A matrix of one bit, placed on the cell of the bit `b`, is the matrix placed on the block
`b`. -/
theorem placeCell_of_one (hb : b + 1 ≤ B) (M : Bool → Bool → K) :
    placeCell (k := 1) hb (Matrix.of fun x' x : Fin 1 → Bool => M (x' 0) (x 0)) =
      placeOne B b M := by
  ext s' s
  unfold placeCell placeOne
  rw [dif_pos (by omega : b < B)]
  by_cases h : s' = glueBits b (cellBits hb s') s
  · rw [if_pos h, if_pos]
    · rfl
    · intro j hj
      exact (eq_glueBits_cellBits_iff hb s' s).1 h j (by omega)
  · rw [if_neg h, if_neg]
    intro h'
    exact h ((eq_glueBits_cellBits_iff hb s' s).2 fun j hj => h' j (by omega))

/-- A weight of two bits, placed on the cell of the bits `b`, `b + 1`, is the diagonal matrix of
the weight on the blocks `b`, `b + 1`. -/
theorem placeCell_diagonal (hb : b + 2 ≤ B) (G : Bool → Bool → K) :
    placeCell (k := 2) hb (Matrix.diagonal fun x => G (x 0) (x 1)) = placeDiag B b (b + 1) G := by
  ext s' s
  unfold placeCell placeDiag
  by_cases hs : s' = s
  · subst hs
    rw [if_pos (glueBits_cellBits hb s').symm, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, dif_pos ⟨by omega, by omega⟩]
    rfl
  · rw [Matrix.diagonal_apply_ne _ hs]
    split_ifs with h
    · refine Matrix.diagonal_apply_ne _ fun h' => hs ?_
      rw [h, h', glueBits_cellBits]
    · rfl

/-- Exchanging the two bits of the cell of the bits `b`, `b + 1` exchanges these two bits of the
word. -/
theorem glueBits_comp_swap (hb : b + 2 ≤ B) (s : Fin B → Bool) :
    glueBits b (cellBits (k := 2) hb s ∘ Equiv.swap 0 1) s = swapBits b s := by
  funext j
  by_cases h0 : (j : ℕ) = b
  · have e : j = ⟨b + ((0 : Fin 2) : ℕ), by simp only [Fin.val_zero]; omega⟩ :=
      Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [e, glueBits_add hb]
    have e' : (⟨b + ((0 : Fin 2) : ℕ), by simp only [Fin.val_zero]; omega⟩ : Fin B) =
        ⟨b, by omega⟩ := Fin.ext (by simp)
    rw [e', swapBits_apply_left (by omega)]
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    rfl
  · by_cases h1 : (j : ℕ) = b + 1
    · have e : j = ⟨b + ((1 : Fin 2) : ℕ), by simp only [Fin.val_one]; omega⟩ :=
        Fin.ext (by simp only [Fin.val_one]; omega)
      rw [e, glueBits_add hb]
      have e' : (⟨b + ((1 : Fin 2) : ℕ), by simp only [Fin.val_one]; omega⟩ : Fin B) =
          ⟨b + 1, by omega⟩ := Fin.ext (by simp)
      rw [e', swapBits_apply_right (by omega)]
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      unfold cellBits
      congr 1
    · rw [glueBits_of_not _ _ (by omega), swapBits_apply_of_ne s j h0 h1]

/-! ### A cell word placed on the row -/

section Place

variable [NeZero r] (c d : K) (wt : Fin r → K × K) {w : List RawLetter}

/-- A cell word of one bit that acts on the code of its cell as a multiple of a matrix of one
bit acts, moved to the bit `b`, on the code of the row as the multiple of the matrix placed on
the block `b`. -/
theorem wordOp_place_of_one (hb : b < B) (hw : ∀ l ∈ w, l.2.1 ≤ 1)
    (h0 : ∀ l ∈ w, l.1 = true → 1 ≤ l.2.1) {a : K} {M : Bool → Bool → K}
    (h : ActsOnCode (B := 1) (wordOp c d wt (w.map (RawLetter.toLetter 3 r)))
      (a • Matrix.of fun x' x : Fin 1 → Bool => M (x' 0) (x 0)))
    (s : Fin B → Bool) :
    wordOp c d wt ((place (2 * b) w).map (RawLetter.toLetter (2 * B + 1) r)) (codeVec B s) =
      a • ∑ s', placeOne B b M s' s • codeVec B s' := by
  have hb' : b + 1 ≤ B := hb
  rw [ActsOnCode.place c d wt hb' (fun l hl => by have := hw l hl; omega) h0 h s,
    placeCell_smul, placeCell_of_one, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s' _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

/-- A cell word of two bits that acts on the code of its cell as a multiple of the diagonal
matrix of a weight acts, moved to the bit `b`, on the code of the row as the multiple of the
diagonal matrix of the weight on the blocks `b`, `b + 1`. -/
theorem wordOp_place_diagonal (hb : b + 1 < B) (hw : ∀ l ∈ w, l.2.1 ≤ 3)
    (h0 : ∀ l ∈ w, l.1 = true → 1 ≤ l.2.1) {a : K} {G : Bool → Bool → K}
    (h : ActsOnCode (B := 2) (wordOp c d wt (w.map (RawLetter.toLetter 5 r)))
      (a • Matrix.diagonal fun x : Fin 2 → Bool => G (x 0) (x 1)))
    (s : Fin B → Bool) :
    wordOp c d wt ((place (2 * b) w).map (RawLetter.toLetter (2 * B + 1) r)) (codeVec B s) =
      a • ∑ s', placeDiag B b (b + 1) G s' s • codeVec B s' := by
  have hb' : b + 2 ≤ B := hb
  rw [ActsOnCode.place c d wt hb' (fun l hl => by have := hw l hl; omega) h0 h s,
    placeCell_smul, placeCell_diagonal, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s' _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

/-- A cell word of two bits that acts on the code of its cell as the exchange of the two bits
acts, moved to the bit `b`, on the code of the row as the exchange of the bits `b`, `b + 1`. -/
theorem wordOp_place_swap (hb : b + 1 < B) (hw : ∀ l ∈ w, l.2.1 ≤ 3)
    (h0 : ∀ l ∈ w, l.1 = true → 1 ≤ l.2.1)
    (h : ActsOnCode (B := 2) (wordOp c d wt (w.map (RawLetter.toLetter 5 r)))
      (Matrix.of fun x' x : Fin 2 → Bool => if x' = x ∘ Equiv.swap 0 1 then 1 else 0))
    (s : Fin B → Bool) :
    wordOp c d wt ((place (2 * b) w).map (RawLetter.toLetter (2 * B + 1) r)) (codeVec B s) =
      codeVec B (swapBits b s) := by
  have hb' : b + 2 ≤ B := hb
  rw [ActsOnCode.place c d wt hb' (fun l hl => by have := hw l hl; omega) h0 h s,
    sum_placeCell_smul hb', Finset.sum_eq_single (cellBits hb' s ∘ Equiv.swap 0 1)]
  · rw [Matrix.of_apply, if_pos rfl, one_smul, glueBits_comp_swap]
  · intro x _ hx
    rw [Matrix.of_apply, if_neg hx, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Place

/-! ### The word of the network of a formula -/

/-- **The word of the network of a formula on the partition with one block.** Let `T` be a table
of cell words whose letters lie before the last tooth of their cell and make no new vertex over
its first tooth. Suppose that, in the model with the parameters `c`, `d` and the weights `wt`,
the six words of one bit act on the code of the cell `t b t` as the scalars `κ 0, …, κ 5` times
the matrices of the six operators of one bit, the words of the equality and of the disjunction
act on the code of the cell `t b t b t` as `κ 6`, `κ 7` times the diagonal matrices of their
weights, and the word of the exchange exchanges the two bits. Then the operator of the word of
the network of a formula sends the partition with one block to the product of the scalars times
the monomial of the network times the number of satisfying assignments times itself. -/
theorem wordOp_netWord_cnfNet [NeZero r] (c d : K) (wt : Fin r → K × K) (δ : K) (hδ : δ ≠ 0)
    (hΔ : δ ^ 2 - 1 ≠ 0) (T : Fin 9 → List RawLetter) (κ : Fin 8 → K)
    (hT₁ : ∀ k : Fin 9, k.val < 6 → ∀ l ∈ T k, l.2.1 ≤ 1) (hT₂ : ∀ k, ∀ l ∈ T k, l.2.1 ≤ 3)
    (hT₀ : ∀ k, ∀ l ∈ T k, l.1 = true → 1 ≤ l.2.1)
    (hP : ActsOnCode (B := 1) (wordOp c d wt ((T 0).map (RawLetter.toLetter 3 r)))
      (κ 0 • Matrix.of fun x' x : Fin 1 → Bool => mP δ (x' 0) (x 0)))
    (hQ : ActsOnCode (B := 1) (wordOp c d wt ((T 1).map (RawLetter.toLetter 3 r)))
      (κ 1 • Matrix.of fun x' x : Fin 1 → Bool => mQ δ (x' 0) (x 0)))
    (h0 : ActsOnCode (B := 1) (wordOp c d wt ((T 2).map (RawLetter.toLetter 3 r)))
      (κ 2 • Matrix.of fun x' x : Fin 1 → Bool => m0 (x' 0) (x 0)))
    (hL : ActsOnCode (B := 1) (wordOp c d wt ((T 3).map (RawLetter.toLetter 3 r)))
      (κ 3 • Matrix.of fun x' x : Fin 1 → Bool => mLam (δ ^ 2 - 1) (x' 0) (x 0)))
    (hL' : ActsOnCode (B := 1) (wordOp c d wt ((T 4).map (RawLetter.toLetter 3 r)))
      (κ 4 • Matrix.of fun x' x : Fin 1 → Bool => mLam (1 - (δ ^ 2 - 1)⁻¹) (x' 0) (x 0)))
    (hN : ActsOnCode (B := 1) (wordOp c d wt ((T 5).map (RawLetter.toLetter 3 r)))
      (κ 5 • Matrix.of fun x' x : Fin 1 → Bool => mNeg δ (x' 0) (x 0)))
    (hE : ActsOnCode (B := 2) (wordOp c d wt ((T 6).map (RawLetter.toLetter 5 r)))
      (κ 6 • Matrix.diagonal fun x : Fin 2 → Bool => gE δ (x 0) (x 1)))
    (hO : ActsOnCode (B := 2) (wordOp c d wt ((T 7).map (RawLetter.toLetter 5 r)))
      (κ 7 • Matrix.diagonal fun x : Fin 2 → Bool => gO δ (x 0) (x 1)))
    (hX : ActsOnCode (B := 2) (wordOp c d wt ((T 8).map (RawLetter.toLetter 5 r)))
      (Matrix.of fun x' x : Fin 2 → Bool => if x' = x ∘ Equiv.swap 0 1 then 1 else 0))
    (V : ℕ) (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    wordOp c d wt ((netWord T (cnfNet V Φ).1 (cnfNet V Φ).2).map
        (RawLetter.toLetter (2 * (cnfNet V Φ).1 + 1) r)) (single ⊤ 1) =
      (((cnfNet V Φ).2.map fun op => κ op.1).prod * (netScalar δ V Φ * (numSat V Φ : K))) •
        single ⊤ 1 := by
  have h := act_netWord_cnfNet δ hδ hΔ V Φ hΦ
    (fun w => wordOp c d wt (w.map (RawLetter.toLetter (2 * (cnfNet V Φ).1 + 1) r))) rfl
    (fun u v => by rw [List.map_append, wordOp_append]) (codeVec (cnfNet V Φ).1) T κ ?_ ?_ ?_
  · rw [codeVec_false] at h
    exact h
  · intro k hk b hb x s
    fin_cases k
    · exact wordOp_place_of_one c d wt hb (hT₁ 0 (by decide)) (hT₀ 0) hP s
    · exact wordOp_place_of_one c d wt hb (hT₁ 1 (by decide)) (hT₀ 1) hQ s
    · exact wordOp_place_of_one c d wt hb (hT₁ 2 (by decide)) (hT₀ 2) h0 s
    · exact wordOp_place_of_one c d wt hb (hT₁ 3 (by decide)) (hT₀ 3) hL s
    · exact wordOp_place_of_one c d wt hb (hT₁ 4 (by decide)) (hT₀ 4) hL' s
    · exact wordOp_place_of_one c d wt hb (hT₁ 5 (by decide)) (hT₀ 5) hN s
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
  · intro k hk b hb s
    fin_cases k
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact absurd hk (by decide)
    · exact wordOp_place_diagonal c d wt hb (hT₂ 6) (hT₀ 6) hE s
    · exact wordOp_place_diagonal c d wt hb (hT₂ 7) (hT₀ 7) hO s
  · intro b hb s
    exact wordOp_place_swap c d wt hb (hT₂ 8) (hT₀ 8) hX s

end Graph.Transfer
