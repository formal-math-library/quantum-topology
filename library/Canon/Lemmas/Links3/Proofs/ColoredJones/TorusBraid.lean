import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.ColoredJones.Braid
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.IrreducibleBraiding
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.FullTwist

/-!
# Crossings and torus braids of strands coloured by irreducible modules

The proofs on torus knots let positive crossings act on a tensor power of the irreducible module of
dimension `N` over a field with a unit `A`.  Read at `T = A⁻¹` and with the labels counted from the
other end, these operators are those of the braid words in `ColoredJones.braidMatrix`, conjugate by
a diagonal matrix of quantum factorials.
-/

noncomputable section

open LaurentPolynomial Matrix

namespace Published3.Links.TorusBraid

open Canon.QHolonomicity Canon.QHolonomicity.WeightModule ColoredJones

variable {K : Type*} [Field K] (A : Kˣ)

/-- The value of a Laurent polynomial in `T` at `T = A⁻¹`. -/
def atInv : ℤ[T;T⁻¹] →+* K :=
  eval₂ (Int.castRingHom K) A⁻¹

/-- A power of `T` becomes the opposite power of `A`. -/
theorem atInv_T (z : ℤ) : atInv A (T z) = ((A ^ (-z) : Kˣ) : K) := by
  rw [atInv, eval₂_T, inv_zpow']

/-- The image of the unit `v` is `A⁻²`. -/
theorem units_map_atInv_v : Units.map (atInv A : ℤ[T;T⁻¹] →* K) v = (quantumUnit A)⁻¹ := by
  refine Units.ext ((atInv_T A 2).trans ?_)
  rw [zpow_neg, zpow_ofNat]

/-- The quantum factorials at `T = A⁻¹`. -/
theorem atInv_qFactorial (k : ℕ) :
    atInv A (QuantumGroup.qFactorial v k) = Canon.qFactorial (quantumUnit A) k := by
  rw [QuantumGroup.map_qFactorial, units_map_atInv_v, QuantumGroup.qFactorial_inv,
    QuantumGroup.otherQFactorial_eq]

variable {A} (hA : ∀ k : ℕ, k ≠ 0 → (A : K) ^ k ≠ 1)

include hA

/-- No integral power of `A` but the zeroth is `1`. -/
theorem eq_zero_of_zpow_eq_one (k : ℤ) (hk : A ^ k = 1) : k = 0 := by
  by_contra h
  refine hA k.natAbs (Int.natAbs_ne_zero.2 h) ?_
  rcases Int.natAbs_eq k with e | e
  · rw [e, zpow_natCast] at hk
    simpa using congrArg Units.val hk
  · rw [e, zpow_neg, zpow_natCast, inv_eq_one] at hk
    simpa using congrArg Units.val hk

/-- The Gaussian binomial coefficients at `T = A⁻¹` are quotients of factorials. -/
theorem atInv_qBinomial (j k : ℕ) :
    atInv A (QuantumGroup.qBinomial v (j + k) k) =
      Canon.qFactorial (quantumUnit A) (j + k) *
        ((Canon.qFactorial (quantumUnit A) k)⁻¹ * (Canon.qFactorial (quantumUnit A) j)⁻¹) := by
  have h := congrArg (atInv A) (QuantumGroup.qBinomial_mul_qFactorial v (Nat.le_add_left k j))
  rw [Nat.add_sub_cancel] at h
  simp only [map_mul, atInv_qFactorial] at h
  have hk := qFactorial_quantumUnit_ne_zero (eq_zero_of_zpow_eq_one hA) k
  have hj := qFactorial_quantumUnit_ne_zero (eq_zero_of_zpow_eq_one hA) j
  rw [← h]
  field_simp

/-- The product `{j + k}_k` at `T = A⁻¹`. -/
theorem atInv_braceFactorial (j k : ℕ) :
    atInv A (braceFactorial ((j + k : ℕ) : ℤ) k) =
      (-1) ^ k * raisingScalar A true ^ k *
        (Canon.qFactorial (quantumUnit A) (j + k) *
          (Canon.qFactorial (quantumUnit A) j)⁻¹) := by
  have hs : atInv A (T 2 - T (-2)) = -raisingScalar A true := by
    rw [map_sub, atInv_T, atInv_T, raisingScalar, if_pos rfl, quantumUnit,
      ← zpow_natCast A 2, ← zpow_neg, neg_sub]
    simp
  rw [braceFactorial_natCast, map_mul, map_mul, map_pow, hs, atInv_qFactorial,
    atInv_qBinomial hA, neg_eq_neg_one_mul, mul_pow]
  have hk := qFactorial_quantumUnit_ne_zero (eq_zero_of_zpow_eq_one hA) k
  field_simp

/-- The coefficients of a positive crossing: the two bases differ by quantum factorials, and the
labels are counted from the other end. -/
theorem atInv_rPlus {N : ℕ} (a b c d : Fin N) :
    atInv A (rPlus N (c, d) (a, b)) * (Canon.qFactorial (quantumUnit A) a.rev *
        Canon.qFactorial (quantumUnit A) b.rev) =
      Canon.qFactorial (quantumUnit A) c.rev * Canon.qFactorial (quantumUnit A) d.rev *
        crossingMatrix A true (irreducible A N) (c.rev, d.rev) (a.rev, b.rev) := by
  rw [crossingMatrix, Matrix.of_apply, if_pos rfl,
    braiding_irreducible (eq_zero_of_zpow_eq_one hA), transitionEntry]
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  obtain ⟨d, hd⟩ := d
  simp only [Fin.val_rev, rPlus]
  by_cases hs : c + d = a + b
  swap
  · rw [bPlus, if_neg fun h => hs h.2, if_neg (by omega), map_zero, zero_mul, mul_zero]
  rw [if_pos (by omega)]
  by_cases hbc : b ≤ c
  swap
  · rw [bPlus, if_neg fun h => hbc h.1, map_zero, zero_mul]
    have h0 : irreducibleEntry A true ((N : ℤ) - 1) ((N : ℤ) - 1) ((N - (b + 1) : ℕ) : ℤ)
        ((N - (a + 1) : ℕ) : ℤ) (((N - (b + 1) : ℕ) : ℤ) - ((N - (c + 1) : ℕ) : ℤ)) = 0 := by
      by_contra h
      have := range_of_irreducibleEntry_ne_zero A h
      omega
    rw [h0, mul_zero]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbc
  obtain rfl : a = d + k := by omega
  obtain ⟨r, rfl⟩ : ∃ r, N = d + k + r + 1 := ⟨N - (d + k) - 1, by omega⟩
  obtain ⟨s, hs'⟩ : ∃ s, d + r = b + s := ⟨d + r - b, by omega⟩
  rw [bPlus, if_pos ⟨by omega, hs⟩, Nat.add_sub_cancel_left, fPlus,
    show ((d + k + r + 1 : ℕ) : ℤ) - 1 + (k : ℤ) - ((d + k : ℕ) : ℤ) = ((r + k : ℕ) : ℤ) by
      push_cast; ring,
    show d + k + r + 1 - (d + k + 1) = r by omega, show d + k + r + 1 - (b + 1) = s + k by omega,
    show d + k + r + 1 - (b + k + 1) = s by omega, show d + k + r + 1 - (d + 1) = r + k by omega,
    show ((d + k + r + 1 : ℕ) : ℤ) - 1 = ((d + k + r : ℕ) : ℤ) by push_cast; ring,
    show ((s + k : ℕ) : ℤ) - (s : ℕ) = (k : ℤ) by omega,
    irreducibleEntry_natCast A (by omega) (by omega) (by omega), Nat.add_sub_cancel,
    show d + k + r - (s + k) = b by omega]
  simp only [map_mul, map_pow, map_neg, map_one, atInv_T, atInv_qBinomial hA,
    atInv_braceFactorial hA]
  have hexp : - -((((d + k + r : ℕ) : ℤ) - 2 * ((d + k : ℕ) : ℤ)) *
        (((d + k + r : ℕ) : ℤ) - 2 * (b : ℤ)) + (k : ℤ) * ((k : ℤ) - 1)) =
      entryExponent true ((d + k + r : ℕ) : ℤ) ((d + k + r : ℕ) : ℤ) ((s + k : ℕ) : ℤ) (r : ℤ)
        (k : ℤ) := by
    have h : (s : ℤ) = d + r - b := by omega
    rw [entryExponent, if_pos rfl]
    push_cast
    rw [h]
    ring
  have hsign : (-1 : K) ^ k * (-1) ^ k = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [hexp]
  have h0 := qFactorial_quantumUnit_ne_zero (eq_zero_of_zpow_eq_one hA)
  have hk := h0 k
  have hb' := h0 b
  have hr := h0 r
  have hs'' := h0 s
  field_simp
  linear_combination
    (raisingScalar A true ^ k * Canon.qFactorial (quantumUnit A) (b + k) *
      Canon.qFactorial (quantumUnit A) (r + k) * Canon.qFactorial (quantumUnit A) (s + k)) * hsign

variable (A) in
/-- The product of the quantum factorials of the labels, counted from the other end. -/
def labelFactor (N n : ℕ) (w : Fin n → Fin N) : K :=
  ∏ p, Canon.qFactorial (quantumUnit A) (w p).rev

/-- The factor of a labelling never vanishes. -/
theorem labelFactor_ne_zero (N n : ℕ) (w : Fin n → Fin N) : labelFactor A N n w ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => qFactorial_quantumUnit_ne_zero (eq_zero_of_zpow_eq_one hA) _

/-- The entries of the operator of a positive crossing of two neighbouring strands. -/
theorem atInv_letterMatrix {N n : ℕ} (i : Fin n) (x y : Fin (n + 1) → Fin N) :
    atInv A (YangBaxter.letterMatrix (rPlus N) (rMinus N) (n + 1) (i, true) x y) *
        labelFactor A N (n + 1) y =
      labelFactor A N (n + 1) x * crossingOp A N n i (fun p => (x p).rev) (fun p => (y p).rev) := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have hsplit : ∀ f : Fin (n + 1) → K, ∏ p, f p =
      f i.castSucc * (f i.succ * ∏ p ∈ (Finset.univ.erase i.castSucc).erase i.succ, f p) :=
    fun f => by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  rw [crossingOp, dif_pos i.isLt, localMatrix, Matrix.of_apply, YangBaxter.letterMatrix]
  by_cases h : ∀ p, p ≠ i.castSucc → p ≠ i.succ → x p = y p
  · rw [if_pos fun j h1 h2 => h j (fun e => h1 (congrArg Fin.val e))
        fun e => h2 (congrArg Fin.val e),
      if_pos fun j h1 h2 => congrArg Fin.rev (h j h1 h2), labelFactor, labelFactor,
      hsplit fun p => Canon.qFactorial (quantumUnit A) (y p).rev,
      hsplit fun p => Canon.qFactorial (quantumUnit A) (x p).rev]
    have hrest : ∏ p ∈ (Finset.univ.erase i.castSucc).erase i.succ,
          Canon.qFactorial (quantumUnit A) (x p).rev =
        ∏ p ∈ (Finset.univ.erase i.castSucc).erase i.succ,
          Canon.qFactorial (quantumUnit A) (y p).rev :=
      Finset.prod_congr rfl fun p hp => by
        rw [h p (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)]
    have key := atInv_rPlus hA (y i.castSucc) (y i.succ) (x i.castSucc) (x i.succ)
    have hl : ∀ hp, (⟨i, hp⟩ : Fin (n + 1)) = i.castSucc := fun _ => rfl
    have hr : ∀ hp, (⟨i + 1, hp⟩ : Fin (n + 1)) = i.succ := fun _ => rfl
    rw [hrest, cond_true, hl, hr]
    linear_combination (∏ p ∈ (Finset.univ.erase i.castSucc).erase i.succ,
      Canon.qFactorial (quantumUnit A) (y p).rev) * key
  · rw [if_neg fun h' => h fun p h1 h2 => h' p (fun e => h1 (Fin.ext e)) fun e => h2 (Fin.ext e),
      if_neg fun h' => h fun p h1 h2 => Fin.rev_injective (h' p h1 h2), map_zero, zero_mul,
      mul_zero]

/-- A word of positive letters acts, up to the change of basis, by the product of its crossings. -/
theorem map_braidMatrix_positive {N n : ℕ} (l : List (Fin n)) :
    (braidMatrix N (n + 1) (l.map fun i => (i, true))).map (atInv A) *
        diagonal (labelFactor A N (n + 1)) =
      diagonal (labelFactor A N (n + 1)) *
        (l.map fun i : Fin n => crossingOp A N n i).prod.submatrix
          (fun w p => (w p).rev) (fun w p => (w p).rev) := by
  let e : (Fin (n + 1) → Fin N) ≃ (Fin (n + 1) → Fin N) := Equiv.piCongrRight fun _ => Fin.revPerm
  change _ = _ * (l.map fun i : Fin n => crossingOp A N n i).prod.submatrix e e
  induction l with
  | nil =>
    rw [braidMatrix, YangBaxter.wordMatrix, List.map_nil, List.map_nil, List.map_nil, List.prod_nil,
      List.prod_nil, submatrix_one_equiv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one]
  | cons i l ih =>
    have hi : (YangBaxter.letterMatrix (rPlus N) (rMinus N) (n + 1) (i, true)).map (atInv A) *
        diagonal (labelFactor A N (n + 1)) =
        diagonal (labelFactor A N (n + 1)) * (crossingOp A N n i).submatrix e e := by
      ext x y
      rw [mul_diagonal, diagonal_mul, Matrix.map_apply, atInv_letterMatrix hA]
      rfl
    have hw : (braidMatrix N (n + 1) ((i :: l).map fun i => (i, true))).map (atInv A) =
        (YangBaxter.letterMatrix (rPlus N) (rMinus N) (n + 1) (i, true)).map (atInv A) *
          (braidMatrix N (n + 1) (l.map fun i => (i, true))).map (atInv A) := by
      rw [← Matrix.map_mul]
      rfl
    rw [hw, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hi, Matrix.mul_assoc, submatrix_mul_equiv]
    rfl

/-- **One crossing.**  The crossing of the strands `i` and `i + 1` is the operator of the word with
the one letter `σ_i`, at `T = A⁻¹` and with the labels counted from the other end, conjugate by the
diagonal matrix of the factors of the labellings, which do not vanish.  If there is no strand
`i + 1`, the word is empty. -/
theorem map_braidMatrix_crossingOp (N n i : ℕ) :
    (∀ w, labelFactor A N (n + 1) w ≠ 0) ∧
      (braidMatrix N (n + 1) (if h : i < n then [(⟨i, h⟩, true)] else [])).map (atInv A) *
          diagonal (labelFactor A N (n + 1)) =
        diagonal (labelFactor A N (n + 1)) *
          (crossingOp A N n i).submatrix (fun w p => (w p).rev) (fun w p => (w p).rev) := by
  refine ⟨labelFactor_ne_zero hA N (n + 1), ?_⟩
  by_cases h : i < n
  · have key := map_braidMatrix_positive hA (N := N) [(⟨i, h⟩ : Fin n)]
    rw [dif_pos h]
    rw [List.map_singleton, List.map_singleton, List.prod_singleton] at key
    exact key
  · have key := map_braidMatrix_positive hA (N := N) ([] : List (Fin n))
    rw [dif_neg h, crossingOp, dif_neg h]
    exact key

/-- **The torus braid.**  The braid that moves one strand across all others acts by the operator of
the word `σ_0 ⋯ σ_{n-1}`, at `T = A⁻¹` and with the labels counted from the other end, conjugate by
the same diagonal matrix. -/
theorem map_braidMatrix_torusMatrix (N n : ℕ) :
    (∀ w, labelFactor A N (n + 1) w ≠ 0) ∧
      (braidMatrix N (n + 1) ((List.finRange n).map fun i => (i, true))).map (atInv A) *
          diagonal (labelFactor A N (n + 1)) =
        diagonal (labelFactor A N (n + 1)) *
          (torusMatrix A N n).submatrix (fun w p => (w p).rev) (fun w p => (w p).rev) := by
  have h : torusMatrix A N n =
      ((List.finRange n).map fun i : Fin n => crossingOp A N n i).prod := by
    rw [torusMatrix, Canon.TorusKnotJones.ascProd, ← List.map_coe_finRange_eq_range, List.map_map]
    simp only [zero_add]
    rfl
  rw [h]
  exact ⟨labelFactor_ne_zero hA N (n + 1), map_braidMatrix_positive hA _⟩

end Published3.Links.TorusBraid
