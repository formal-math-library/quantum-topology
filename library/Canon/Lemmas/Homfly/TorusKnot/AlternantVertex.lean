/-
The vertex operator in finitely many variables.
-/
import Canon.Lemmas.Homfly.TorusKnot.VarsigmaBasic
import Canon.Lemmas.SymmetricFunction.PowerSumDual
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The vertex operator against the alternant

In `N` variables, multiplied by the alternant of the staircase, the operator `vertexOp a m` of
positive index is `ς(a) q^((m+1-2N) a/2)` times the sum of the products of `x_i ^ m` with the
substitutions `x_i ↦ q^a x_i`.

## Main definitions

* `Homfly.TorusKnot.powerSumVariables`: the substitution of `N` variables in the power sums.
* `Homfly.TorusKnot.scaleVariable`: the multiplication of one variable by a scalar.

## Main results

* `Homfly.TorusKnot.alternant_mul_coeff_ratio`: the partial fractions of `∏ (1 - s x y)/(1 - x y)`.
* `Homfly.TorusKnot.powerSumVariables_vertexOp_mul_alternant`: the operator in `N` variables.
-/

noncomputable section

open Finset TopologicalVertex

namespace Homfly.TorusKnot

section Ratio

variable {K : Type*} [Field K] {N : ℕ}

/-- The partial fractions of `∏ (1 - s x y) / (1 - x y)` in the variable `y`. -/
theorem prod_sub_eq_partialFractions (x : Fin N → K) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) (s : K) :
    ∏ j, (1 - Polynomial.C (s * x j) * Polynomial.X) =
      Polynomial.C (s ^ N) * ∏ j, (1 - Polynomial.C (x j) * Polynomial.X) +
        ∑ i, Polynomial.C ((1 - s) * ∏ j ∈ univ.erase i, (x i - s * x j) / (x i - x j)) *
          ∏ j ∈ univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X) := by
  classical
  have hdeg : ∀ (S : Finset (Fin N)) (c : Fin N → K),
      (∏ j ∈ S, (1 - Polynomial.C (c j) * Polynomial.X)).natDegree ≤ S.card := fun S c =>
    (Polynomial.natDegree_prod_le _ _).trans <| by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun j _ => by compute_degree!
  have hcoeff : ∀ c : Fin N → K,
      (∏ j, (1 - Polynomial.C (c j) * Polynomial.X)).coeff N = ∏ j, (-c j) := fun c => by
    have h := Polynomial.coeff_prod_of_natDegree_le
      univ (fun j => 1 - Polynomial.C (c j) * Polynomial.X) 1 fun j _ => by compute_degree!
    rw [card_univ, Fintype.card_fin, mul_one] at h
    rw [h]
    exact prod_congr rfl fun j _ => by simp [Polynomial.coeff_one]
  rw [← sub_eq_zero]
  set D := ∏ j, (1 - Polynomial.C (s * x j) * Polynomial.X) -
      (Polynomial.C (s ^ N) * ∏ j, (1 - Polynomial.C (x j) * Polynomial.X) +
        ∑ i, Polynomial.C ((1 - s) * ∏ j ∈ univ.erase i, (x i - s * x j) / (x i - x j)) *
          ∏ j ∈ univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X)) with hD
  have hlt : D.degree < (N : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    have hsmall : ∀ i : Fin N,
        (∏ j ∈ univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X)).coeff k = 0 := fun i =>
      Polynomial.coeff_eq_zero_of_natDegree_lt <| lt_of_lt_of_le
        (lt_of_le_of_lt (hdeg _ x) (card_lt_card (erase_ssubset (mem_univ i))))
        (by simpa using hk)
    rw [hD, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff, sum_eq_zero fun i _ => by rw [Polynomial.coeff_C_mul, hsmall i,
        mul_zero], add_zero]
    rcases (show N ≤ k from hk).eq_or_lt with rfl | hlt
    · rw [hcoeff, hcoeff]
      simp only [← mul_neg, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, Polynomial.coeff_eq_zero_of_natDegree_lt,
        mul_zero, sub_zero] <;> exact lt_of_le_of_lt (hdeg _ _) (by simpa using hlt)
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun i => (x i)⁻¹) univ
    (fun i _ j _ h => hx (inv_injective h)) (by simpa using hlt) fun i _ => ?_
  simp only [hD, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [prod_eq_zero (f := fun j => 1 - x j * (x i)⁻¹) (mem_univ i)
    (by rw [mul_inv_cancel₀ (h0 i), sub_self]), mul_zero, zero_add,
    Fintype.sum_eq_single i fun k hk => by
      rw [prod_eq_zero (f := fun j => 1 - x j * (x i)⁻¹) (mem_erase.2 ⟨hk.symm, mem_univ i⟩)
        (by rw [mul_inv_cancel₀ (h0 i), sub_self]), mul_zero]]
  rw [← mul_prod_erase univ _ (mem_univ i), mul_inv_cancel_right₀ (h0 i), mul_assoc,
    ← prod_mul_distrib, ← mul_sub, prod_congr rfl, sub_self, mul_zero]
  intro j hj
  have h1 : x i - x j ≠ 0 := sub_ne_zero.2 fun e => (mem_erase.1 hj).1 (hx e.symm)
  field_simp [h0 i]

/-- The coefficients of `∏ (1 - s x y) / (1 - x y)` are power sums with weights. -/
theorem coeff_prod_ratio (x : Fin N → K) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (s : K) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
        (∏ j, JacobiTrudi.geomSeries (x j) * (1 - PowerSeries.C (s * x j) * PowerSeries.X)) =
      ∑ i, (1 - s) * (∏ j ∈ univ.erase i, (x i - s * x j) / (x i - x j)) * x i ^ n := by
  classical
  set φ := Polynomial.coeToPowerSeries.ringHom (R := K)
  have hlin : ∀ c : K, φ (1 - Polynomial.C c * Polynomial.X) =
      1 - PowerSeries.C c * PowerSeries.X := fun c => by simp [φ]
  have hC : ∀ c : K, φ (Polynomial.C c) = PowerSeries.C c := fun c => by simp [φ]
  have h := congrArg φ (prod_sub_eq_partialFractions x hx h0 s)
  rw [map_add, map_mul, map_prod, map_prod, map_sum, hC] at h
  simp only [hlin] at h
  have hgeom : ∀ i, φ (∏ j ∈ univ.erase i, (1 - Polynomial.C (x j) * Polynomial.X)) *
      ∏ j, JacobiTrudi.geomSeries (x j) = JacobiTrudi.geomSeries (x i) := fun i => by
    rw [map_prod, ← mul_prod_erase univ _ (mem_univ i), mul_left_comm, ← prod_mul_distrib,
      prod_eq_one fun j _ => ?_, mul_one]
    rw [hlin, mul_comm, JacobiTrudi.geomSeries_mul]
  rw [prod_mul_distrib, h, mul_add, map_add, mul_left_comm, ← prod_mul_distrib,
    prod_eq_one fun j _ => JacobiTrudi.geomSeries_mul (x j), mul_one, PowerSeries.coeff_C,
    if_neg hn.ne', zero_add, mul_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul φ, hC, mul_left_comm, mul_comm _ (φ _), hgeom, PowerSeries.coeff_C_mul,
    JacobiTrudi.geomSeries, PowerSeries.coeff_mk]

/-- Multiplying one variable multiplies a Vandermonde determinant by a ratio of products. -/
theorem det_pow_update_mul (x : Fin N → K) (hx : Function.Injective x) (e : Fin N → ℕ)
    (he : ∀ k, e k < N) (i : Fin N) (z : K) :
    Matrix.det (Matrix.of fun k j : Fin N => Function.update x i z j ^ e k) =
      Matrix.det (Matrix.of fun k j : Fin N => x j ^ e k) *
        ∏ j ∈ univ.erase i, (z - x j) / (x i - x j) := by
  classical
  set A : Matrix (Fin N) (Fin N) K := Matrix.of fun k j => x j ^ e k with hA
  set g : Polynomial K := ∑ k, Polynomial.monomial (e k) (A.adjugate i k) with hg
  have heval : ∀ w, g.eval w = (A.updateCol i fun k => w ^ e k).det := fun w => by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hg, Polynomial.eval_finsetSum]
    simp [Matrix.mulVec, dotProduct]
  have hdeg : g.degree < ((univ : Finset (Fin N)).card : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff
      (WithBot.bot_lt_coe _)).2 fun k _ => lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_)
    simpa using he k
  have hrow : (A.updateCol i fun k => z ^ e k) =
      Matrix.of fun k j : Fin N => Function.update x i z j ^ e k := by
    ext k j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [hA, h]
  have hg' := Lagrange.eq_interpolate (hx.injOn) hdeg
  rw [← hrow, ← heval z, hg', Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Fintype.sum_eq_single i, Polynomial.eval_mul, Polynomial.eval_C, heval (x i)]
  · rw [show (A.updateCol i fun k => x i ^ e k) = A from Matrix.updateCol_eq_self A i,
      Lagrange.basis, Polynomial.eval_prod]
    refine congrArg _ (prod_congr rfl fun j _ => ?_)
    simp [Lagrange.basisDivisor, div_eq_inv_mul]
  · intro k hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, heval (x k), Matrix.det_zero_of_column_eq hk,
      zero_mul]
    intro r
    simp [hA, hk]

end Ratio

section Variables

variable {L : Type*} [Field L] [Algebra ℚ L] {N : ℕ}

/-- The substitution of `N` variables: the power sum `p_(j+1)` goes to `∑ x ^ (j + 1)`. -/
def powerSumVariables (L : Type*) [CommRing L] (N : ℕ) :
    MvPolynomial ℕ L →ₐ[L] MvPolynomial (Fin N) L :=
  MvPolynomial.aeval fun j => ∑ i, MvPolynomial.X i ^ (j + 1)

/-- The substitution `x_i ↦ t x_i`. -/
def scaleVariable (i : Fin N) (t : L) : MvPolynomial (Fin N) L →ₐ[L] MvPolynomial (Fin N) L :=
  MvPolynomial.aeval (Function.update MvPolynomial.X i (MvPolynomial.C t * MvPolynomial.X i))

omit [Algebra ℚ L] in
/-- The substitution `x_i ↦ t x_i` on a monomial. -/
theorem scaleVariable_monomial (i : Fin N) (t c : L) (e : Fin N →₀ ℕ) :
    scaleVariable i t (MvPolynomial.monomial e c) = MvPolynomial.monomial e (t ^ e i * c) := by
  classical
  have h : (e.prod fun j k => (Function.update MvPolynomial.X i
        (MvPolynomial.C t * MvPolynomial.X i) : Fin N → MvPolynomial (Fin N) L) j ^ k) =
      MvPolynomial.C (t ^ e i) * MvPolynomial.monomial e 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => MvPolynomial.X j ^ e j) (mem_univ i), Function.update_self,
      mul_pow, map_pow, mul_assoc, prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.1 hj).1]]
  rw [scaleVariable, MvPolynomial.aeval_monomial, h, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_comm]

omit [Algebra ℚ L] in
/-- The coefficient of `y ^ n` in `∏ (1 - s x y) / (1 - x y)` against the alternant. -/
theorem alternant_mul_coeff_ratio {s t : L} (hts : t * s = 1) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (∏ j, JacobiTrudi.geomSeries (MvPolynomial.X j : MvPolynomial (Fin N) L) *
        (1 - PowerSeries.C (MvPolynomial.C s * MvPolynomial.X j) * PowerSeries.X)) *
      alternantPoly L (fun _ => 0) =
      MvPolynomial.C ((t - 1) * s ^ N) *
        ∑ i, MvPolynomial.X i ^ n * scaleVariable i t (alternantPoly L fun _ => 0) := by
  classical
  let φ := algebraMap (MvPolynomial (Fin N) L) (FractionRing (MvPolynomial (Fin N) L))
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set x : Fin N → FractionRing (MvPolynomial (Fin N) L) := fun j => φ (MvPolynomial.X j) with hx
  set s' := φ (MvPolynomial.C s) with hs'
  set t' := φ (MvPolynomial.C t) with ht'
  have hts' : t' * s' = 1 := by rw [hs', ht', ← map_mul, ← map_mul, hts, map_one, map_one]
  have hxi : Function.Injective x := hφ.comp MvPolynomial.X_injective
  have hx0 : ∀ i, x i ≠ 0 := fun i =>
    (map_ne_zero_iff φ hφ).2 (MvPolynomial.X_ne_zero i)
  set e : Fin N → ℕ := betaSeq fun _ => 0 with he
  have hlt : ∀ k, e k < N := fun k => by
    have := k.isLt
    simp only [he, betaSeq]
    omega
  have hΔ : φ (alternantPoly L fun _ => 0) = Matrix.det (Matrix.of fun k j => x j ^ e k) := by
    rw [alternantPoly, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun k j => map_pow φ _ _)
  have hT : ∀ i, φ (scaleVariable i t (alternantPoly L fun _ => 0)) =
      Matrix.det (Matrix.of fun k j => Function.update x i (t' * x i) j ^ e k) := fun i => by
    rw [alternantPoly, AlgHom.map_det, RingHom.map_det]
    refine congrArg _ (Matrix.ext fun k j => ?_)
    show φ (scaleVariable i t (MvPolynomial.X j ^ e k)) = _
    rw [map_pow, map_pow, Matrix.of_apply, scaleVariable, MvPolynomial.aeval_X]
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self, Function.update_self, map_mul]
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  apply hφ
  rw [map_mul, hΔ, ← PowerSeries.coeff_map φ, map_prod,
    prod_congr rfl (g := fun j =>
      JacobiTrudi.geomSeries (x j) * (1 - PowerSeries.C (s' * x j) * PowerSeries.X)) fun j _ => ?_,
    coeff_prod_ratio x hxi hx0 s' hn, sum_mul, map_mul, map_sum, mul_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [map_mul φ (MvPolynomial.X i ^ n), map_pow, hT, det_pow_update_mul x hxi e hlt i,
      prod_congr rfl (g := fun j => s' * ((t' * x i - x j) / (x i - x j))) fun j _ => by
        rw [← mul_div_assoc, mul_sub, ← mul_assoc s', mul_comm s' t', hts', one_mul],
      prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hN : s' ^ N = s' ^ (N - 1) * s' := by
      rw [← pow_succ, Nat.sub_add_cancel i.pos]
    rw [map_mul, map_sub, map_pow, map_one, map_mul, map_sub, map_pow, map_one, ← hs', ← ht']
    rw [hN]
    linear_combination
      (-(x i ^ n * Matrix.det (Matrix.of fun k j => x j ^ e k) * s' ^ (N - 1) *
        ∏ j ∈ univ.erase i, (t' * x i - x j) / (x i - x j))) * hts'
  · rw [map_mul, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, map_mul]
    congr 1
    ext d
    simp [JacobiTrudi.geomSeries, hx]

end Variables

variable {F : Type*} [Field F] [Algebra ℚ F] {N : ℕ}

/-- The vertex series in `N` variables against the alternant. -/
theorem powerSumVariables_vertexCoeff_mul_alternant (a : F) {n : ℕ} (hn : 0 < n) :
    powerSumVariables (LaurentSeries F) N (vertexCoeff a n) * alternantPoly _ (fun _ => 0) =
      MvPolynomial.C ((halfPow a ^ 2 - 1) * halfPow (-a) ^ (2 * N) * halfPow a ^ n) *
        ∑ i, MvPolynomial.X i ^ n *
          scaleVariable i (halfPow a ^ 2) (alternantPoly _ fun _ => 0) := by
  set h := halfPow a with hh
  set g := halfPow (-a) with hg
  have hhg : h * g = 1 := halfPow_mul_neg a
  have hs : h ^ 2 * g ^ 2 = 1 := by rw [← mul_pow, hhg, one_pow]
  have key : powerSumVariables (LaurentSeries F) N (vertexCoeff a n) =
      SymmetricFunction.completeOfPowerSum (fun k => MvPolynomial.C h ^ k * ∑ i,
        (MvPolynomial.X i ^ k + -(MvPolynomial.C (g ^ 2) * MvPolynomial.X i) ^ k)) n := by
    refine (SymmetricFunction.ringHom_completeOfPowerSum
      (powerSumVariables (LaurentSeries F) N).toRingHom _ n).trans
        (SymmetricFunction.completeOfPowerSum_congr (fun k hk => ?_) n)
    show powerSumVariables (LaurentSeries F) N _ = _
    rw [map_mul, powerSumVariables, MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq,
      mul_sum, mul_sum, show k - 1 + 1 = k by omega]
    refine sum_congr rfl fun i _ => ?_
    rw [varsigma_eq_halfPow, ← mul_neg, ← halfPow_pow, ← halfPow_pow, mul_pow, map_sub, map_pow,
      map_pow, ← hh, ← hg]
    have e1 : (MvPolynomial.C h : MvPolynomial (Fin N) (LaurentSeries F)) * MvPolynomial.C g = 1 := by
      rw [← map_mul, hhg, map_one]
    have e2 : (MvPolynomial.C h : MvPolynomial (Fin N) (LaurentSeries F)) ^ k *
        MvPolynomial.C g ^ k = 1 := by rw [← mul_pow, e1, one_pow]
    rw [map_pow, ← pow_mul, mul_comm 2 k, pow_mul]
    linear_combination (MvPolynomial.C g ^ k * MvPolynomial.X i ^ k) * e2
  rw [key, SymmetricFunction.completeOfPowerSum_scale, ← SymmetricFunction.coeff_completeSeries,
    SymmetricFunction.completeSeries_sum, mul_assoc, prod_congr rfl (g := fun j =>
      JacobiTrudi.geomSeries (MvPolynomial.X j : MvPolynomial (Fin N) (LaurentSeries F)) *
        (1 - PowerSeries.C (MvPolynomial.C (g ^ 2) * MvPolynomial.X j) * PowerSeries.X))
      fun j _ => ?_, alternant_mul_coeff_ratio hs hn, ← mul_assoc, ← map_pow, ← map_mul, pow_mul]
  · congr 2
    ring
  · rw [← SymmetricFunction.completeSeries_pow, ← SymmetricFunction.completeSeries_neg_pow,
      ← SymmetricFunction.completeSeries_add]
    rfl

/-- **The vertex operator of positive index against the alternant**: it is the sum over the
variables of the products of `x_i ^ m` with the substitutions `x_i ↦ q^a x_i`, up to a scalar. -/
theorem powerSumVariables_vertexOp_mul_alternant (a : F) {m : ℕ} (hm : 0 < m)
    (G : MvPolynomial ℕ (LaurentSeries F)) :
    powerSumVariables (LaurentSeries F) N (vertexOp a (m : ℤ) G) * alternantPoly _ (fun _ => 0) =
      MvPolynomial.C (varsigma a * halfPow (((m : F) + 1 - 2 * (N : F)) * a)) *
        ∑ i, MvPolynomial.X i ^ m * scaleVariable i (halfPow a ^ 2)
          (powerSumVariables (LaurentSeries F) N G * alternantPoly _ fun _ => 0) := by
  set ν := powerSumVariables (LaurentSeries F) N with hν
  set Δ := alternantPoly (LaurentSeries F) (fun _ : Fin N => 0)
  set h := halfPow a with hh
  have hscal : varsigma a * halfPow (((m : F) + 1 - 2 * (N : F)) * a) =
      (h ^ 2 - 1) * halfPow (-a) ^ (2 * N) * h ^ m := by
    rw [hh, halfPow_pow, halfPow_pow, halfPow_pow, varsigma_eq_halfPow,
      sub_mul (halfPow a) (halfPow (-a)), sub_mul (halfPow ((2 : ℕ) * a)) 1, one_mul,
      sub_mul _ (halfPow _) (halfPow ((m : F) * a)), ← halfPow_add, ← halfPow_add, ← halfPow_add,
      ← halfPow_add, ← halfPow_add]
    push_cast
    congr 2 <;> ring
  have hT : ∀ i, Polynomial.eval₂ ν.toRingHom (MvPolynomial.C h * MvPolynomial.X i) (shift a G) =
      scaleVariable i (h ^ 2) (ν G) := by
    intro i
    have hr : (Polynomial.eval₂RingHom ν.toRingHom (MvPolynomial.C h * MvPolynomial.X i)).comp
        (shift a) = ((scaleVariable i (h ^ 2)).comp ν).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun j => ?_
      · simp [shift, hν]
      · simp only [RingHom.comp_apply, shift, MvPolynomial.eval₂Hom_X', map_add, map_mul, map_pow,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.comp_apply, hν, powerSumVariables,
          MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_sum,
          scaleVariable]
        have hu : ∀ l ∈ univ.erase i, (Function.update MvPolynomial.X i
            (MvPolynomial.C h ^ 2 * MvPolynomial.X i) : Fin N → MvPolynomial (Fin N)
              (LaurentSeries F)) l ^ (j + 1) = MvPolynomial.X l ^ (j + 1) := fun l hl => by
          rw [Function.update_of_ne (mem_erase.1 hl).1]
        rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i), Function.update_self,
          sum_congr rfl hu]
        rw [add_assoc, add_right_inj, varsigma_eq_halfPow, ← mul_neg, ← halfPow_pow,
          ← halfPow_pow, ← hh, map_sub, map_pow, map_pow, mul_pow, mul_pow]
        have e : (MvPolynomial.C (halfPow (-a)) : MvPolynomial (Fin N) (LaurentSeries F)) ^ (j + 1) *
            MvPolynomial.C h ^ (j + 1) = 1 := by
          rw [← mul_pow, ← map_mul, mul_comm, halfPow_mul_neg, map_one, one_pow]
        rw [← pow_mul, mul_comm 2, pow_mul]
        linear_combination (-(MvPolynomial.X i ^ (j + 1))) * e
    exact RingHom.congr_fun hr G
  rw [hscal]
  have hmono : ∀ P : Polynomial (MvPolynomial ℕ (LaurentSeries F)),
      ν (P.sum fun j c => vertexCoeffInt a ((m : ℤ) + j) * c) * Δ =
        MvPolynomial.C ((h ^ 2 - 1) * halfPow (-a) ^ (2 * N) * h ^ m) *
          ∑ i, MvPolynomial.X i ^ m * scaleVariable i (h ^ 2) Δ *
            Polynomial.eval₂ ν.toRingHom (MvPolynomial.C h * MvPolynomial.X i) P := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => mul_add _ _ _), map_add,
        add_mul, hp, hq, ← mul_add, ← sum_add_distrib]
      simp only [Polynomial.eval₂_add, mul_add]
    | monomial j c =>
      rw [Polynomial.sum_monomial_index _ _ (by simp), ← Nat.cast_add, map_mul, mul_right_comm,
        show vertexCoeffInt a ((m + j : ℕ) : ℤ) = vertexCoeff a (m + j) by
          rw [vertexCoeffInt, if_pos (by positivity), Int.toNat_natCast],
        powerSumVariables_vertexCoeff_mul_alternant a (by omega), ← hh, mul_assoc, sum_mul, mul_sum,
        mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval₂_monomial]
      simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      ring
  show ν ((shift a G).sum fun j c => vertexCoeffInt a ((m : ℤ) + j) * c) * Δ = _
  rw [hmono]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [hT, map_mul]
  ring

end Homfly.TorusKnot
