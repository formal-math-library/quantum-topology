import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Substitution
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients of the exponential of a nilpotent substitution

For a matrix `N` over a field of characteristic `p` with `N ^ p = 0`, the substitution given by
`exp(t N) = ∑_{b < p} t ^ b N ^ b / b!` has coefficient operators `expOp p N m` in every degree
`m` of `t`.  They multiply by binomial coefficients, `expOp p N 1` is the derivation of `N`, and
operators of commuting matrices commute.

## Main definitions

* `GarsideBaxter.FiniteGeneration.expMat`: the truncated exponential.
* `GarsideBaxter.FiniteGeneration.expOp`: the coefficient operators.

## Main statements

* `expOp_mul_expOp`: composition.
* `expOp_pow_char`: the `p`-th power of the operator in a degree that is a power of `p` is zero.
* `isWeightedHomogeneous_expOp`: the shift of weights.
-/

noncomputable section

open MvPolynomial TensorProduct
open scoped Nat

namespace GarsideBaxter.FiniteGeneration

open Substitution

variable {k : Type*} [Field k] (p : ℕ) {σ : Type*} [Fintype σ] [DecidableEq σ]
  (N : Matrix σ σ k) {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The truncated exponential `∑_{b < p} x ^ b N ^ b / b!`. -/
def expMat (x : R) : Matrix σ σ R :=
  ∑ b ∈ Finset.range p, (((b ! : k)⁻¹) • x ^ b) • (N ^ b).map (algebraMap k R)

/-- The entries of the truncated exponential. -/
theorem expMat_apply (x : R) (i j : σ) :
    expMat p N x i j = ∑ b ∈ Finset.range p, (((b ! : k)⁻¹) * (N ^ b) i j) • x ^ b := by
  rw [expMat, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_mul_assoc, mul_comm (x ^ b),
    ← Algebra.smul_def, smul_smul]

/-- The exponential is natural in the coefficients. -/
theorem map_expMat (φ : R →ₐ[k] S) (x : R) : (expMat p N x).map φ = expMat p N (φ x) := by
  ext i j
  simp [expMat_apply, map_sum]

/-- A matrix commuting with `N` commutes with the exponential. -/
theorem commute_expMat {M : Matrix σ σ R} (h : Commute M (N.map (algebraMap k R))) (x : R) :
    Commute M (expMat p N x) := by
  refine Commute.sum_right _ _ _ fun b _ => Commute.smul_right ?_ _
  have e : (N ^ b).map (algebraMap k R) = N.map (algebraMap k R) ^ b :=
    map_pow (algebraMap k R).mapMatrix N b
  rw [e]
  exact h.pow_right b

variable {N} [Fact p.Prime] [CharP k p]

omit [Fintype σ] [DecidableEq σ] in
/-- The factorials below `p` are units. -/
theorem factorial_cast_ne_zero {b : ℕ} (hb : b < p) : (b ! : k) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff k p]
  exact fun h => not_le.2 hb ((Nat.Prime.dvd_factorial Fact.out).1 h)

/-- The exponential turns sums into products. -/
theorem expMat_mul_expMat (hN : N ^ p = 0) (x y : R) :
    expMat p N x * expMat p N y = expMat p N (x + y) := by
  have hmap : ∀ b, (N ^ b).map (algebraMap k R) = N.map (algebraMap k R) ^ b :=
    fun b => map_pow (algebraMap k R).mapMatrix N b
  have hzero : ∀ b, p ≤ b → N.map (algebraMap k R) ^ b = 0 := fun b hb => by
    rw [← hmap, pow_eq_zero_of_le hb hN]
    simp
  have hterm : ∀ b c, b < p → c < p →
      ((b ! : k)⁻¹ • x ^ b) • N.map (algebraMap k R) ^ b *
          (((c ! : k)⁻¹ • y ^ c) • N.map (algebraMap k R) ^ c) =
        (((b + c) ! : k)⁻¹ • ((b + c).choose b • (x ^ b * y ^ c))) •
          N.map (algebraMap k R) ^ (b + c) := by
    intro b c hb hc
    rcases lt_or_ge (b + c) p with hbc | hbc
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
      congr 1
      have hd := factorial_cast_ne_zero (k := k) p hbc
      have hb' := factorial_cast_ne_zero (k := k) p hb
      have hc' := factorial_cast_ne_zero (k := k) p hc
      have key : (b ! : k)⁻¹ * (c ! : k)⁻¹ = ((b + c) ! : k)⁻¹ * ((b + c).choose b : k) := by
        field_simp
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b c),
          Nat.add_sub_cancel_left]
        push_cast
        ring
      rw [smul_mul_smul_comm, key, mul_smul, Nat.cast_smul_eq_nsmul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add, hzero _ hbc, smul_zero,
        smul_zero]
  simp only [expMat, hmap]
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    Finset.sum_congr rfl fun z hz => hterm z.1 z.2 (Finset.mem_range.1 (Finset.mem_product.1 hz).1)
      (Finset.mem_range.1 (Finset.mem_product.1 hz).2),
    ← Finset.sum_filter_of_ne (p := fun z : ℕ × ℕ => z.1 + z.2 < p) fun z _ hz =>
      lt_of_not_ge fun h => hz (by rw [hzero _ h, smul_zero])]
  symm
  simp only [add_pow, Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun z _ => (z.2, z.1 - z.2)) (fun z _ => ⟨z.1 + z.2, z.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_range] at hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hz
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · rintro ⟨d, b⟩ hz
    simp only [Finset.mem_sigma, Finset.mem_range] at hz
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · intro z hz
    simp
  · rintro ⟨d, b⟩ hz
    simp only [Finset.mem_sigma, Finset.mem_range] at hz
    obtain ⟨c, rfl⟩ : ∃ c, d = b + c := ⟨d - b, by omega⟩
    simp only [Nat.add_sub_cancel_left, nsmul_eq_mul]
    congr 2
    ring

variable (N) in
/-- The coefficient of `t ^ m` of the substitution `exp(t N)`. -/
def expOp (m : ℕ) : Module.End k (MvPolynomial σ k) :=
  op (expMat p N (Polynomial.X : Polynomial k)) (Polynomial.lcoeff k m)

omit [Fact p.Prime] [CharP k p] in
/-- Operators of a substitution that commutes with `N` commute with `expOp p N m`. -/
theorem commute_op_expOp {A : Type*} [CommRing A] [Algebra k A] (M : Matrix σ σ A)
    (hM : Commute M (N.map (algebraMap k A))) (f : A →ₗ[k] k) (m : ℕ) :
    Commute (op M f) (expOp p N m) := by
  let iL : A →ₐ[k] A ⊗[k] Polynomial k := Algebra.TensorProduct.includeLeft
  let iR : Polynomial k →ₐ[k] A ⊗[k] Polynomial k := Algebra.TensorProduct.includeRight
  have hcomm : Commute (M.map iL) ((expMat p N (Polynomial.X : Polynomial k)).map iR) := by
    rw [map_expMat]
    refine commute_expMat p N ?_ _
    have e : N.map (algebraMap k (A ⊗[k] Polynomial k)) = (N.map (algebraMap k A)).map iL := by
      ext i j
      simp [iL, Algebra.TensorProduct.algebraMap_apply]
    rw [e]
    exact hM.map iL.toRingHom.mapMatrix
  show op M f * op _ _ = op _ _ * op M f
  rw [op_op, op_op, hcomm.eq]
  let c : A ⊗[k] Polynomial k →ₐ[k] Polynomial k ⊗[k] A :=
    (Algebra.TensorProduct.comm k A (Polynomial k)).toAlgHom
  have e1 : ∀ (L : Matrix σ σ (Polynomial k)) (M : Matrix σ σ A),
      (L.map iR * M.map iL).map c =
        L.map (Algebra.TensorProduct.includeLeft : _ →ₐ[k] Polynomial k ⊗[k] A) *
          M.map (Algebra.TensorProduct.includeRight : _ →ₐ[k] Polynomial k ⊗[k] A) := fun L M => by
    rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 1
  rw [← e1, op_map]
  congr 1
  exact TensorProduct.ext' fun a q => by simp [c, mul_comm]

omit [Fact p.Prime] [CharP k p] in
/-- Coefficient operators of commuting matrices commute. -/
theorem commute_expOp {N' : Matrix σ σ k} (h : Commute N N') (a b : ℕ) :
    Commute (expOp p N a) (expOp p N' b) := by
  refine commute_op_expOp p _ ?_ _ b
  exact (commute_expMat p N (h.symm.map (algebraMap k (Polynomial k)).mapMatrix) _).symm

/-- **Composition.** -/
theorem expOp_mul_expOp (hN : N ^ p = 0) (a b : ℕ) :
    expOp p N a * expOp p N b = (a + b).choose a • expOp p N (a + b) := by
  let iL : Polynomial k →ₐ[k] Polynomial k ⊗[k] Polynomial k := Algebra.TensorProduct.includeLeft
  let iR : Polynomial k →ₐ[k] Polynomial k ⊗[k] Polynomial k := Algebra.TensorProduct.includeRight
  let Δ : Polynomial k →ₐ[k] Polynomial k ⊗[k] Polynomial k :=
    Polynomial.aeval (iL Polynomial.X + iR Polynomial.X)
  have e : (expMat p N Polynomial.X).map iL * (expMat p N Polynomial.X).map iR =
      (expMat p N Polynomial.X).map Δ := by
    rw [map_expMat, map_expMat, map_expMat, expMat_mul_expMat p hN]
    simp [Δ]
  rw [expOp, expOp, op_op, e, op_map, ← Nat.cast_smul_eq_nsmul k, expOp, ← op_smul]
  congr 1
  refine Polynomial.lhom_ext' fun n => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Polynomial.monomial_one_right_eq_X_pow, AlgHom.toLinearMap_apply,
    map_pow, Δ, Polynomial.aeval_X, add_pow, map_sum, LinearMap.smul_apply]
  simp only [iL, iR, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← nsmul_eq_mul']
  simp only [map_nsmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, nsmul_eq_mul, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · by_cases hn : n = a + b
    · subst hn; simp
    · rw [if_neg (Ne.symm hn)]
      by_cases ha : a ≤ n
      · rw [if_neg (show b ≠ n - a by omega)]; simp
      · simp [Nat.choose_eq_zero_of_lt (not_le.1 ha)]
  · intro c _ hc
    simp [Ne.symm hc]
  · intro ha
    simp only [Finset.mem_range, not_lt] at ha
    simp [Nat.choose_eq_zero_of_lt (show n < a by omega)]

omit [Fact p.Prime] [CharP k p] in
/-- The operator in degree zero is the identity. -/
theorem expOp_zero (hp : 0 < p) : expOp p N 0 = 1 := by
  let ε : Polynomial k →ₐ[k] k := Polynomial.aeval 0
  have hlc : Polynomial.lcoeff k 0 = (LinearMap.id : k →ₗ[k] k) ∘ₗ ε.toLinearMap :=
    LinearMap.ext fun q => by simp [ε, Polynomial.coeff_zero_eq_aeval_zero]
  rw [expOp, hlc, ← op_map, map_expMat]
  have h1 : expMat p N (ε Polynomial.X) = 1 := by
    rw [show ε Polynomial.X = 0 by simp [ε], expMat, Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [zero_pow hb]
    · intro h; exact absurd (Finset.mem_range.2 hp) h
  rw [h1, op_one]

/-- The `p`-th power in a degree which is a power of `p` is zero. -/
theorem expOp_pow_char (hN : N ^ p = 0) (l : ℕ) : expOp p N (p ^ l) ^ p = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpow : ∀ j : ℕ, ∃ c : ℕ, expOp p N (p ^ l) ^ j = c • expOp p N (j * p ^ l) := fun j => by
    induction j with
    | zero => exact ⟨1, by rw [pow_zero, zero_mul, one_smul, expOp_zero p hp]⟩
    | succ j ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨c * (j * p ^ l + p ^ l).choose (j * p ^ l), ?_⟩
      rw [pow_succ, hc, smul_mul_assoc, expOp_mul_expOp p hN, smul_smul, add_mul, one_mul]
  obtain ⟨c, hc⟩ := hpow (p - 1)
  have hz : (((p - 1) * p ^ l + p ^ l).choose ((p - 1) * p ^ l) : k) = 0 := by
    have e : (p - 1) * p ^ l + p ^ l = p ^ (l + 1) := by
      rw [← add_one_mul, show p - 1 + 1 = p by omega, ← pow_succ']
    rw [e, CharP.cast_eq_zero_iff k p]
    refine Nat.Prime.dvd_choose_pow Fact.out ?_ ?_
    · exact Nat.mul_ne_zero (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt) (pow_pos hp l).ne'
    · rw [← e]
      have := pow_pos hp l
      omega
  rw [← pow_sub_one_mul hp.ne', hc, smul_mul_assoc,
    expOp_mul_expOp p hN, ← Nat.cast_smul_eq_nsmul k (Nat.choose _ _), hz, zero_smul, smul_zero]

variable (N) in
/-- The derivation of `N`. -/
def expDerivation : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) :=
  have hmul : ∀ u v, expOp p N 1 (u * v) = u * expOp p N 1 v + v * expOp p N 1 u := fun u v => by
    refine op_mul_of_derivation _ (Polynomial.aeval (0 : k)) ?_ _ (fun f g => ?_) u v
    · rw [map_expMat, Polynomial.aeval_X, expMat, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [zero_pow hb]
      · intro h; exact absurd (Finset.mem_range.2 (Fact.out : p.Prime).pos) h
    · simp [Polynomial.coeff_zero_eq_aeval_zero, Polynomial.coeff_mul,
        Finset.Nat.antidiagonal_succ, add_comm]
  Derivation.mk' (expOp p N 1) hmul

omit [CharP k p] in
/-- The derivation is the operator at exponent one. -/
@[simp]
theorem expDerivation_apply (u : MvPolynomial σ k) : expDerivation p N u = expOp p N 1 u :=
  rfl

omit [CharP k p] in
/-- The operator at exponent one on a variable. -/
theorem expOp_one_X (j : σ) : expOp p N 1 (X j) = ∑ i, C (N i j) * X i := by
  rw [expOp, op_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.lcoeff_apply, expMat_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.2 (Fact.out : p.Prime).one_lt) h

variable {W : Type*} [AddCommMonoid W] {w : σ → W} {e : W}

omit [Fact p.Prime] [CharP k p] in
/-- If `N` raises the weight by `e`, the operator in degree `m` raises it by `m • e`. -/
theorem isWeightedHomogeneous_expOp (hN : ∀ i j, N i j ≠ 0 → w i = w j + e) (m : ℕ)
    {q : MvPolynomial σ k} {μ : W} (hq : IsWeightedHomogeneous w q μ) :
    IsWeightedHomogeneous w (expOp p N m q) (μ + m • e) := by
  classical
  have hpow : ∀ b i j, (N ^ b) i j ≠ 0 → w i = w j + b • e := fun b => by
    induction b with
    | zero =>
      intro i j h
      rw [pow_zero, Matrix.one_apply] at h
      by_cases hij : i = j
      · rw [hij, zero_smul, add_zero]
      · simp [hij] at h
    | succ b ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [ih i l (left_ne_zero_of_mul hl), hN l j (right_ne_zero_of_mul hl), succ_nsmul,
        add_comm (b • e) e, add_assoc]
  let P : W → Submodule k (MvPolynomial σ (Polynomial k)) := fun a =>
    { carrier := {F | ∀ d b, (coeff d F).coeff b ≠ 0 → Finsupp.weight w d = a + b • e}
      zero_mem' := fun d b h => by simp at h
      add_mem' := fun {F G} hF hG d b h => by
        rw [coeff_add, Polynomial.coeff_add] at h
        by_cases h' : (coeff d F).coeff b = 0
        · rw [h', zero_add] at h; exact hG d b h
        · exact hF d b h'
      smul_mem' := fun r F hF d b h => hF d b fun h' => h (by
        rw [coeff_smul, Polynomial.coeff_smul, h', smul_zero]) }
  intro d hd
  rw [expOp, op_apply, coeff_coeffMap, Polynomial.lcoeff_apply] at hd
  refine subst_mem_of_graded _ P ?_ ?_ ?_ hq d m hd
  · intro d b h
    rw [coeff_one] at h
    by_cases hd : 0 = d
    · subst hd
      rw [if_pos rfl, Polynomial.coeff_one] at h
      by_cases hb : b = 0
      · simp [hb]
      · simp [hb] at h
    · simp [hd] at h
  · intro a a' F G hF hG d b h
    rw [coeff_mul, Polynomial.finsetSum_coeff] at h
    obtain ⟨x, hx, hx'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Polynomial.coeff_mul] at hx'
    obtain ⟨y, hy, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
    rw [← Finset.mem_antidiagonal.1 hx, map_add, hF _ _ (left_ne_zero_of_mul hy'),
      hG _ _ (right_ne_zero_of_mul hy'), ← Finset.mem_antidiagonal.1 hy, add_nsmul]
    abel
  · intro j
    rw [subst_X]
    refine Submodule.sum_mem _ fun i _ d b h => ?_
    rw [coeff_C_mul, coeff_X] at h
    by_cases hd : Finsupp.single i 1 = d
    · rw [if_pos hd, mul_one, expMat_apply, Polynomial.finsetSum_coeff] at h
      obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow] at hc
      by_cases hcb : b = c
      · subst hcb
        rw [if_pos rfl, smul_eq_mul, mul_one] at hc
        rw [← hd, Finsupp.weight_single, one_smul, hpow _ _ _ (right_ne_zero_of_mul hc)]
      · simp [hcb] at hc
    · simp [hd] at h

end GarsideBaxter.FiniteGeneration
