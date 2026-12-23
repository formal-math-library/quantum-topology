/-
The state sum of an irreducible module of quantum `sl₂` is the coloured Jones polynomial.
-/
import Canon.Lemmas.FurtherNotions.ColouredJones.Reversal
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumInvariant.Sl2AdjointBraiding
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.YangBaxter.ColoredJones

/-!
# The state sum of the irreducible modules of quantum `sl₂`

The invariant of Reshetikhin and Turaev of the closure of a braid word is a state sum: the trace of
the braiding operators of a module over a quantum group, weighted by `K_{-2ρ}`.  The coloured Jones
polynomials are a state sum over explicit matrices.  This file shows that the two agree for the
irreducible module of dimension `n + 1` of quantum `sl₂`.

The divided powers of `E` and `F` act on this module by `q`-binomial coefficients, so the product
formula for the `R`-matrix gives the braiding in closed form.  It is the matrix `rMinus (n + 1)` of
a *negative* letter, at `T = s`.  So the state sum of a word is that of its mirror image, which is
that of the word itself at `T = s⁻¹`.

## Main results

* `FurtherNotions.ColouredJones.braiding_weylRep`: the braiding of the irreducible modules.
* `FurtherNotions.ColouredJones.wordTrace_weylRep`: the state sum of a braid word.
-/

open LaurentPolynomial QuantumGroup QuantumInvariant CartanDatum WeightData ColoredJones

open scoped Kronecker TensorProduct

noncomputable section

namespace FurtherNotions.ColouredJones

variable {K : Type*} [Field K] (s : Kˣ) (n : ℕ) (hs : (s : K) ^ 4 ≠ 1)
  (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1)

include hq in
/-- The quantum factorials at `v = s ^ 2` do not vanish when `v` is not a root of unity. -/
theorem qFactorial_sq_ne_zero (t : ℕ) : qFactorial (s ^ 2) t ≠ 0 :=
  KBinomial.qFactorial_ne_zero (fun n hn => by
    have := hq n hn
    rwa [index_typeA_one, zpow_ofNat] at this) t

include hq in
/-- The divided powers of `E` act on the module of dimension `n + 1` by the matrices
`Sl2Weyl.EDiv`. -/
theorem weylRep_dividedPower_E (i : Fin 1) (t : ℕ) :
    weylRep s n hs (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d i)
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) t) =
        Sl2Weyl.EDiv (s ^ 2) n t := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d i = s ^ 2 := by
    rw [Subsingleton.elim i default]
    exact typeA_one_param s
  rw [hv, dividedPowerB, map_smul, map_pow, weylRep_E, Sl2Weyl.E_pow, smul_smul,
    Ring.inverse_eq_inv', inv_mul_cancel₀ (qFactorial_sq_ne_zero s hq t), one_smul]

include hq in
/-- The divided powers of `F` act on the module of dimension `n + 1` by the matrices
`Sl2Weyl.FDiv`. -/
theorem weylRep_dividedPower_F (i : Fin 1) (t : ℕ) :
    weylRep s n hs (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d i)
      (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) i) t) =
        Sl2Weyl.FDiv (s ^ 2) n t := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d i = s ^ 2 := by
    rw [Subsingleton.elim i default]
    exact typeA_one_param s
  rw [hv, dividedPowerB, map_smul, map_pow, weylRep_F, Sl2Weyl.F_pow, smul_smul,
    Ring.inverse_eq_inv', inv_mul_cancel₀ (qFactorial_sq_ne_zero s hq t), one_smul]

include hq in
/-- The braiding of the module of dimension `n + 1` of quantum `sl₂` with itself. -/
theorem braiding_weylRep_apply (c d a b : Fin (n + 1)) :
    braiding (typeA 1) s (weylRep s n hs) (weylRep s n hs) [0] (c, d) (a, b) =
      ((s ^ (((n : ℤ) - 2 * ((c : ℕ) : ℤ)) * ((n : ℤ) - 2 * ((d : ℕ) : ℤ))) : Kˣ) : K) *
        ∑ t ∈ Finset.range (n + 1), (((s ^ 2) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - (((s ^ 2) ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial (s ^ 2) t *
            (Sl2Weyl.EDiv (s ^ 2) n t c b * Sl2Weyl.FDiv (s ^ 2) n t d a) := by
  have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_nat_eq_sum_range _ (n + 1) (fun t ht => by
      rw [weylRep_dividedPower_E s n hs hq 0 t, Sl2Weyl.EDiv_eq_zero_of_lt _ _ ht,
        TensorProduct.zero_tmul, smul_zero]),
    map_mul, kroneckerAlgEquiv_finsum_smul_tmul_diagonal_pair
      (fun μ ν => ((s ^ (typeA 1).scaledWeightForm μ ν : Kˣ) : K)) _ _ _ _
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s n hs))
      (weightProj_eq_diagonal hq (isWeightVector_single_weylRep s n hs)),
    Matrix.submatrix_apply, Matrix.diagonal_mul]
  simp only [id_eq, Prod.swap_prod_mk, scaledWeightForm_typeA_one_eq, map_sum, map_smul,
    weylRep_dividedPower_E s n hs hq, weylRep_dividedPower_F s n hs hq,
    Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  rw [hv]

/-- The coefficient of the divided powers in the product formula for the braiding. -/
theorem coeff_eq_dcoeff_inv (v : Kˣ) (t : ℕ) :
    ((v ^ (t * (t + 1) / 2) : Kˣ) : K) * (1 - ((v ^ (-2 : ℤ) : Kˣ) : K)) ^ t * qFactorial v t =
      Sl2RMatrix.dcoeff v⁻¹ t := by
  have h1 : t * (t + 1) / 2 = t.choose 2 + t := by
    have := Sl2RMatrix.two_mul_choose_two_add t
    rw [Nat.mul_succ]
    omega
  have h2 : (v : K) * (1 - ((v ^ (-2 : ℤ) : Kˣ) : K)) = -1 * (((v⁻¹ : Kˣ) : K) - (v : K)) := by
    have e : v * v ^ (-2 : ℤ) = v⁻¹ := by group
    rw [mul_sub, ← Units.val_mul, e]
    ring
  rw [Sl2RMatrix.dcoeff, inv_inv, qFactorial_inv, h1, pow_add, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, mul_assoc ((v : K) ^ t.choose 2),
    ← mul_pow, h2, mul_pow]
  ring

include hq in
/-- **The braiding of the irreducible modules of quantum `sl₂`** is the inverse braiding operator
of the coloured Jones state sum, at `T = s`. -/
theorem braiding_weylRep :
    braiding (typeA 1) s (weylRep s n hs) (weylRep s n hs) [0] =
      (rMinus (n + 1)).map (eval₂ (Int.castRingHom K) s) := by
  have hv : Units.map ((eval₂ (Int.castRingHom K) s : ℤ[T;T⁻¹] →+* K) : ℤ[T;T⁻¹] →* K) v =
      s ^ 2 := by
    refine Units.ext ?_
    change eval₂ (Int.castRingHom K) s (T 2) = _
    rw [eval₂_T]
    rfl
  rw [rMinus_succ, Matrix.map_smul' _ _ _ (map_mul _), YangBaxter.braidingPairInv_map, hv, eval₂_T]
  ext ⟨c, d⟩ ⟨a, b⟩
  rw [braiding_weylRep_apply s n hs hq, Matrix.smul_apply, Sl2RMatrix.braidingPairInv,
    Matrix.of_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  · rw [Sl2RMatrix.cartanFun, ← Units.val_mul, inv_zpow', ← zpow_natCast s 2, ← zpow_mul,
      ← zpow_add]
    congr 2
    push_cast
    ring
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [coeff_eq_dcoeff_inv, Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply, Sl2Weyl.EDiv_apply,
      Sl2Weyl.FDiv_apply, qBinomial_inv, qBinomial_inv]

/-- The operator of a word on a tensor power is the matrix of the reversed word. -/
theorem wordOp_eq_wordMatrix_reverse {N m : ℕ} (c : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (w : List (Fin (m - 1) × Bool)) :
    IsLinkValue.wordOp c w = YangBaxter.wordMatrix c c⁻¹ m w.reverse := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [IsLinkValue.wordOp, ih, List.reverse_cons, YangBaxter.wordMatrix_append,
      YangBaxter.wordMatrix_cons, YangBaxter.wordMatrix_nil, mul_one]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b <;> rfl

/-- The operator `K_{-2ρ}` on a tensor power of the module of dimension `n + 1`. -/
theorem powOp_weylRep_twoRho (m : ℕ) :
    (IsLinkValue.powOp (weylRep s n hs (Uq.K K (s ^ (typeA 1).index)
      (RootDatum.rootLattice (typeA 1)) (-(typeA 1).twoRho))) :
        Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) K) =
      Matrix.diagonal fun a => ((s ^ (-(2 * ((((n + 1 : ℕ) : ℤ) - 1) * (m : ℤ) -
        2 * ∑ j, ((a j : ℕ) : ℤ)))) : Kˣ) : K) := by
  ext a b
  rw [IsLinkValue.powOp, Matrix.of_apply, weylRep_K]
  by_cases h : a = b
  · subst h
    rw [Matrix.diagonal_apply_eq]
    simp only [Matrix.diagonal_apply_eq]
    rw [← Units.coe_prod, ← YangBaxter.zpow_finsetSum]
    congr 2
    rw [Finsupp.neg_apply, twoRho_typeA_one, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [Matrix.diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.diagonal_apply_ne _ hj)

include hq in
/-- **The state sum of an irreducible module of quantum `sl₂`** on a braid word is the framed
coloured Jones polynomial of the word, at `T = s⁻¹`. -/
theorem wordTrace_weylRep {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    wordTrace (typeA 1) s (weylRep s n hs) [0] w =
      eval₂ (Int.castRingHom K) s⁻¹ (framed (n + 1) (m + 1) w) := by
  have hinv : ((rMinus (n + 1)).map (eval₂ (Int.castRingHom K) s))⁻¹ =
      (rPlus (n + 1)).map (eval₂ (Int.castRingHom K) s) :=
    Matrix.inv_eq_left_inv (by
      rw [← Matrix.map_mul, rPlus_mul_rMinus_eq_one, Matrix.map_one _ (map_zero _) (map_one _)])
  rw [wordTrace, braiding_weylRep s n hs hq, wordOp_eq_wordMatrix_reverse, hinv,
    YangBaxter.wordMatrix_map, ← YangBaxter.wordMatrix_mirror, powOp_weylRep_twoRho,
    ← eval₂_invert, ← framed_reverse, ← framed_mirror, framed, map_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, map_mul, eval₂_T, mul_comm]
  rfl

end FurtherNotions.ColouredJones
