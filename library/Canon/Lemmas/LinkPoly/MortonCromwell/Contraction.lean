import Canon.Lemmas.LinkPoly.MortonCromwell.Model

/-!
# Closing the last strand of the middle piece

The middle piece is `(1 ⊗ S'²) (S² ⊗ 1) (1 ⊗ S')` on three strands; closing its last strand is the
contraction computed in two stages by `preClose` and `closeWith`.
-/

namespace LinkPoly.MortonCromwell

open YangBaxter

variable {K : Type*} [CommRing K] {n : ℕ}

/-- A product of two operators of letters at the same place. -/
theorem letterMatrix_mul_letterMatrix {m : ℕ} [NeZero (n * n)]
    (X X' Y Y' Z Z' : Matrix (Fin n × Fin n) (Fin n × Fin n) K) (i : Fin (m - 1)) (b b' c : Bool)
    (h : (bif b then X else X') * (bif b' then Y else Y') = bif c then Z else Z') :
    letterMatrix X X' m (i, b) * letterMatrix Y Y' m (i, b') = letterMatrix Z Z' m (i, c) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => NeZero.ne (n * n) (by rw [e, zero_mul])
  refine (codeMatrix n m).injective ?_
  rw [map_mul, codeMatrix_letterMatrix, codeMatrix_letterMatrix, codeMatrix_letterMatrix,
    digitOp_mul (pow_pos hn _)]
  · congr 1
    simp only [pairMatrix, ← h]
    exact (Matrix.submatrix_mul_equiv _ _ _ (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) _)
  · rw [← pow_two, ← pow_add]
    exact pow_dvd_pow n (by omega)

/-- An operator of a letter on the last two of three strands, times a matrix. -/
theorem letterMatrix_one_mul_apply (X X' : Matrix (Fin n × Fin n) (Fin n × Fin n) K)
    (M : Matrix (Fin 3 → Fin n) (Fin 3 → Fin n) K) (f g : Fin 3 → Fin n) :
    (letterMatrix X X' 3 ((1 : Fin 2), true) * M) f g =
      ∑ u, ∑ v, X (f 1, f 2) (u, v) * M ![f 0, u, v] g := by
  rw [Matrix.mul_apply]
  unfold letterMatrix
  simp only [ite_mul, zero_mul]
  refine (sum_agree_pair (p := (1 : Fin 3)) (p' := 2) (by decide) f fun h =>
    X (f 1, f 2) (h 1, h 2) * M h g).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have e : Function.update (Function.update f 1 u) 2 v = ![f 0, u, v] := by
    funext j
    fin_cases j <;> simp [Function.update]
  rw [e]
  simp

/-- An operator of a letter on the first two of three strands, times a matrix. -/
theorem letterMatrix_zero_mul_apply (X X' : Matrix (Fin n × Fin n) (Fin n × Fin n) K)
    (M : Matrix (Fin 3 → Fin n) (Fin 3 → Fin n) K) (f g : Fin 3 → Fin n) :
    (letterMatrix X X' 3 ((0 : Fin 2), true) * M) f g =
      ∑ u, ∑ v, X (f 0, f 1) (u, v) * M ![u, v, f 2] g := by
  rw [Matrix.mul_apply]
  unfold letterMatrix
  simp only [ite_mul, zero_mul]
  refine (sum_agree_pair (p := (0 : Fin 3)) (p' := 1) (by decide) f fun h =>
    X (f 0, f 1) (h 0, h 1) * M h g).trans ?_
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have e : Function.update (Function.update f 0 u) 1 v = ![u, v, f 2] := by
    funext j
    fin_cases j <;> simp [Function.update]
  rw [e]
  simp

/-- An operator of a letter on the last two of three strands between given labels. -/
theorem letterMatrix_one_apply (X X' : Matrix (Fin n × Fin n) (Fin n × Fin n) K)
    (a b c a' b' c' : Fin n) :
    letterMatrix X X' 3 ((1 : Fin 2), true) ![a, b, c] ![a', b', c'] =
      if a = a' then X (b, c) (b', c') else 0 := by
  unfold letterMatrix
  refine if_congr ⟨fun h => h 0 (by decide) (by decide), fun h j h1 h2 => ?_⟩ rfl rfl
  fin_cases j <;> simp_all

/-- **The closed middle piece** as a two-stage contraction. -/
theorem closeThird_middleWord [NeZero (n * n)] (μ : Fin n → ZMod 101)
    (S S' : Matrix (Fin n × Fin n) (Fin n × Fin n) (ZMod 101)) :
    closeThird μ (wordMatrix S S' 3 middleWord) =
      closeWith (S * S) (preClose μ (S' * S') S') := by
  have hM : wordMatrix S S' 3 middleWord =
      letterMatrix (S' * S') (S' * S') 3 ((1 : Fin 2), true) *
        (letterMatrix (S * S) (S * S) 3 ((0 : Fin 2), true) *
          letterMatrix S' S' 3 ((1 : Fin 2), true)) := by
    have e1 := letterMatrix_mul_letterMatrix S S' S S' (S' * S') (S' * S') (m := 3) (1 : Fin 2)
      false false true rfl
    have e2 := letterMatrix_mul_letterMatrix S S' S S' (S * S) (S * S) (m := 3) (0 : Fin 2)
      true true true rfl
    have e3 : letterMatrix S S' 3 ((1 : Fin 2), false) =
        letterMatrix S' S' 3 ((1 : Fin 2), true) := by
      ext f g
      simp [letterMatrix]
    rw [← e1, ← e2, ← e3]
    simp [middleWord, wordMatrix, Matrix.mul_assoc]
  funext i j
  obtain ⟨b, c⟩ := i
  obtain ⟨b', c'⟩ := j
  rw [closeThird, hM]
  simp only [letterMatrix_one_mul_apply, letterMatrix_zero_mul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, letterMatrix_one_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, if_true,
    closeWith, preClose, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun x₁ _ => ?_
  ring

end LinkPoly.MortonCromwell
