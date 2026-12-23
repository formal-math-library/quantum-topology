/-
Pairs of matrices of SU(n) that commute up to a primitive root of unity.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Heisenberg pairs

Two matrices `A`, `B` of `SU(n)` with `AB = ω BA` for a primitive `n`-th root of unity `ω` generate
the matrices as a vector space, and they are unique up to a simultaneous conjugation.

## Main definition

* `FurtherTheory.Faithful.IsHeisenbergPair`

## Main results

* `FurtherTheory.Faithful.IsHeisenbergPair.eq_sum`: the products `AʲBᵏ` span the matrices;
* `FurtherTheory.Faithful.IsHeisenbergPair.exists_conj`: uniqueness.
-/

open Finset Matrix FlatConnection

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {ω : ℂ} {A B A' B' : specialUnitaryGroup (Fin n) ℂ}

/-- The irreducible pair `A`, `B` of matrices of `SU(n)` commutes up to the primitive root of unity
`ω`. -/
structure IsHeisenbergPair (ω : ℂ) (A B : specialUnitaryGroup (Fin n) ℂ) : Prop where
  isPrimitiveRoot : IsPrimitiveRoot ω n
  mul_eq : A.1 * B.1 = ω • (B.1 * A.1)
  isIrreducible : IsIrreducible ![A, B]

/-- The matrix `V` is the skew-Hermitian part of a multiple of `P`. -/
def IsSkewMultiple (P V : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ a : ℂ, V = a • P - star (a • P)

theorem IsSkewMultiple.of_smul {P V : Matrix (Fin n) (Fin n) ℂ} {u : ℂ}
    (h : IsSkewMultiple (u • P) V) : IsSkewMultiple P V :=
  have ⟨a, ha⟩ := h
  ⟨a * u, by rw [ha, smul_smul]⟩

theorem IsSkewMultiple.star_eq {P V : Matrix (Fin n) (Fin n) ℂ} (h : IsSkewMultiple P V) :
    star V = -V := by
  obtain ⟨a, rfl⟩ := h
  rw [star_sub, star_star, neg_sub]

namespace IsHeisenbergPair

theorem pos (h : IsHeisenbergPair ω A B) : 0 < n := h.isIrreducible.1

theorem mul_star_eq_one (h : IsHeisenbergPair ω A B) : ω * star ω = 1 := by
  have h1 := Complex.norm_eq_one_of_pow_eq_one h.isPrimitiveRoot.pow_eq_one h.pos.ne'
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

/-- The exchanged pair. -/
theorem swap (h : IsHeisenbergPair ω A B) : IsHeisenbergPair ω⁻¹ B A := by
  have h0 := h.isPrimitiveRoot.ne_zero h.pos.ne'
  refine ⟨h.isPrimitiveRoot.inv, by rw [h.mul_eq, smul_smul, inv_mul_cancel₀ h0, one_smul],
    h.pos, fun W hW => h.isIrreducible.2 W fun x => ?_⟩
  fin_cases x
  · exact hW 1
  · exact hW 0

theorem mul_pow_eq (h : IsHeisenbergPair ω A B) (k : ℕ) :
    A.1 * B.1 ^ k = ω ^ k • (B.1 ^ k * A.1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h.mul_eq, mul_smul_comm, smul_smul,
      pow_succ ω, ← mul_assoc]

theorem pow_mul_eq (h : IsHeisenbergPair ω A B) (j : ℕ) :
    A.1 ^ j * B.1 = ω ^ j • (B.1 * A.1 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h.mul_eq, smul_mul_assoc, smul_smul,
      pow_succ ω, mul_assoc]

/-- The `n`-th power of a matrix of a Heisenberg pair is a sign. -/
theorem pow_eq (h : IsHeisenbergPair ω A B) : A.1 ^ n = (-(-1) ^ n : ℂ) • 1 := by
  set p := A.1.charpoly with hp
  have hn : p.natDegree = n := by simp [hp, Matrix.charpoly_natDegree_eq_dim]
  have h1 : p.comp (Polynomial.C ω * Polynomial.X) = p := Polynomial.funext fun x => by
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Matrix.eval_charpoly, Matrix.eval_charpoly]
    have h2 : (scalar (Fin n) (ω * x) - A.1) * B.1 = ω • (B.1 * (scalar (Fin n) x - A.1)) := by
      rw [sub_mul, h.mul_eq, mul_sub, smul_sub]
      congr 1
      simp [← smul_one_eq_diagonal, smul_smul]
    have h3 := congrArg det h2
    rwa [det_mul, det_smul, det_mul, (mem_specialUnitaryGroup_iff.1 B.2).2, mul_one, one_mul,
      Fintype.card_fin, h.isPrimitiveRoot.pow_eq_one, one_mul] at h3
  have h2 : ∀ j, 0 < j → j < n → p.coeff j = 0 := fun j h0 hj => by
    have h3 := congrArg (fun q : Polynomial ℂ => q.coeff j) h1
    rw [Polynomial.comp_C_mul_X_coeff] at h3
    have h4 : p.coeff j * (ω ^ j - 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h4).resolve_right
      (sub_ne_zero.2 (h.isPrimitiveRoot.pow_ne_one_of_pos_of_lt h0.ne' hj))
  have h3 : p.coeff 0 = (-1) ^ n := by
    have h4 := Matrix.det_eq_sign_charpoly_coeff A.1
    rw [(mem_specialUnitaryGroup_iff.1 A.2).2, Fintype.card_fin] at h4
    have h5 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : ℂ) ^ n * (-h4) + p.coeff 0 * (-h5)
  have h4 : p = Polynomial.X ^ n + Polynomial.C ((-1) ^ n) := by
    ext j
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    obtain rfl | h0 := Nat.eq_zero_or_pos j
    · simp [h3, h.pos.ne]
    obtain hj | rfl | hj := lt_trichotomy j n
    · simp [h2 j h0 hj, h0.ne', hj.ne]
    · have h5 := (A.1.charpoly_monic).coeff_natDegree
      rw [← hp, hn] at h5
      simp [h5, h0.ne']
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hn ▸ hj)]
      simp [h0.ne', hj.ne']
  have h5 := Matrix.aeval_self_charpoly A.1
  rw [← hp, h4, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h5
  rw [eq_neg_of_add_eq_zero_left h5, neg_smul, Algebra.algebraMap_eq_smul_one]

/-- Products of a Heisenberg pair with a power that is no multiple of `n` have trace zero. -/
theorem trace_eq_zero_left (h : IsHeisenbergPair ω A B) (j : ℕ) {k : ℕ} (hk : ¬n ∣ k) :
    (A.1 ^ j * B.1 ^ k).trace = 0 := by
  have h1 : (A.1 ^ j * B.1 ^ k).trace = ω ^ k * (A.1 ^ j * B.1 ^ k).trace := by
    have h2 : A.1 * (A.1 ^ j * B.1 ^ k) = ω ^ k • (A.1 ^ j * B.1 ^ k * A.1) := by
      rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, h.mul_pow_eq, mul_smul_comm, mul_assoc]
    have h3 := congrArg (fun X => (star A.1 * X).trace) h2
    simp only [mul_smul_comm, trace_smul, smul_eq_mul] at h3
    rwa [← mul_assoc, su_star_mul, one_mul, trace_mul_comm (star A.1), mul_assoc _ A.1, su_mul_star,
      mul_one] at h3
  have h2 : ω ^ k ≠ 1 := fun h2 => hk ((h.isPrimitiveRoot.pow_eq_one_iff_dvd k).1 h2)
  have h3 : (ω ^ k - 1) * (A.1 ^ j * B.1 ^ k).trace = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h2)

theorem trace_eq_zero_right (h : IsHeisenbergPair ω A B) {j : ℕ} (hj : ¬n ∣ j) (k : ℕ) :
    (A.1 ^ j * B.1 ^ k).trace = 0 := by
  rw [trace_mul_comm]
  exact h.swap.trace_eq_zero_left k hj

/-- The power of a product. -/
theorem exists_pow_mul_pow_eq (h : IsHeisenbergPair ω A B) (k : ℕ) :
    ∃ u : ℂ, A.1 ^ k * B.1 ^ k = u • (A.1 * B.1) ^ k := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨u * ω ^ k, ?_⟩
    calc A.1 ^ (k + 1) * B.1 ^ (k + 1) = A.1 * (A.1 ^ k * B.1 ^ k) * B.1 := by
          rw [pow_succ', pow_succ, mul_assoc, mul_assoc, mul_assoc]
      _ = (u * ω ^ k) • (A.1 * (B.1 * A.1) ^ k * B.1) := by
          rw [hu, h.mul_eq, _root_.smul_pow, smul_smul, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [← mul_pow_mul, mul_assoc, pow_succ]

/-- The power of the product in the other order. -/
theorem exists_pow_mul_pow_eq_swap (h : IsHeisenbergPair ω A B) (k : ℕ) :
    ∃ u : ℂ, A.1 ^ k * B.1 ^ k = u • (B.1 * A.1) ^ k := by
  obtain ⟨u, hu⟩ := h.exists_pow_mul_pow_eq k
  exact ⟨u * ω ^ k, by rw [hu, h.mul_eq, _root_.smul_pow, smul_smul]⟩

end IsHeisenbergPair

/-- The sum of the translates of a matrix under the powers of two matrices whose `n`-th powers are
the same sign is an intertwiner. -/
theorem mul_sum_translate {ε : ℂ} (hε : ε * star ε = 1) (h' : A'.1 ^ n = ε • 1)
    (h : A.1 ^ n = ε • 1) (X : Matrix (Fin n) (Fin n) ℂ) :
    A'.1 * ∑ j ∈ range n, A'.1 ^ j * X * star (A.1 ^ j) =
      (∑ j ∈ range n, A'.1 ^ j * X * star (A.1 ^ j)) * A.1 := by
  have h1 : ∑ j ∈ range n, A'.1 ^ (j + 1) * X * star (A.1 ^ (j + 1)) =
      ∑ j ∈ range n, A'.1 ^ j * X * star (A.1 ^ j) := by
    have h2 := (sum_range_succ (fun j => A'.1 ^ j * X * star (A.1 ^ j)) n).symm.trans
      (sum_range_succ' (fun j => A'.1 ^ j * X * star (A.1 ^ j)) n)
    rw [h', h, star_smul, star_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
      _root_.mul_comm (star ε), hε, one_smul] at h2
    simpa using h2.symm
  conv_rhs => rw [← h1]
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ' A.1, StarMul.star_mul, pow_succ', mul_assoc _ (_ * _) A.1, mul_assoc (star _),
    su_star_mul, mul_one]
  simp only [mul_assoc]

/-- The sum of the translates of a matrix under the products of powers of two pairs. -/
def translateSum (A' B' A B : specialUnitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ j ∈ range n, A'.1 ^ j * (∑ k ∈ range n, B'.1 ^ k * M * star (B.1 ^ k)) * star (A.1 ^ j)

theorem translateSum_eq (A' B' A B : specialUnitaryGroup (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) : translateSum A' B' A B M =
      ∑ j ∈ range n, ∑ k ∈ range n, A'.1 ^ j * B'.1 ^ k * M * star (A.1 ^ j * B.1 ^ k) := by
  simp only [translateSum, mul_sum, sum_mul, StarMul.star_mul, mul_assoc]

namespace IsHeisenbergPair

variable (h' : IsHeisenbergPair ω A' B') (h : IsHeisenbergPair ω A B)
  (M : Matrix (Fin n) (Fin n) ℂ)

include h h'

theorem mul_translateSum : A'.1 * translateSum A' B' A B M = translateSum A' B' A B M * A.1 :=
  mul_sum_translate (by simp [← _root_.mul_pow]) h'.pow_eq h.pow_eq _

theorem mul_translateSum_right :
    B'.1 * translateSum A' B' A B M = translateSum A' B' A B M * B.1 := by
  have h1 := mul_sum_translate (by simp [← _root_.mul_pow]) h'.swap.pow_eq h.swap.pow_eq M
  rw [translateSum, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have h0 : ω ^ j * star ω ^ j = 1 := by rw [← _root_.mul_pow, h.mul_star_eq_one, one_pow]
  have h2 : B'.1 * A'.1 ^ j = star ω ^ j • (A'.1 ^ j * B'.1) := by
    rw [h'.pow_mul_eq, smul_smul, _root_.mul_comm, h0, one_smul]
  have h3 : B.1 * star (A.1 ^ j) = ω ^ j • (star (A.1 ^ j) * B.1) := by
    have h4 := congrArg (fun X => star (A ^ j).1 * X * star (A ^ j).1) (h.pow_mul_eq j)
    simp only [SubmonoidClass.coe_pow, mul_smul_comm, smul_mul_assoc] at h4
    rw [← mul_assoc (star _), ← SubmonoidClass.coe_pow, su_star_mul, one_mul, mul_assoc (star _),
      mul_assoc B.1, su_mul_star, mul_one] at h4
    exact h4
  rw [← mul_assoc, ← mul_assoc, h2, smul_mul_assoc, smul_mul_assoc, mul_assoc _ B'.1, h1,
    ← mul_assoc, mul_assoc _ B.1, h3, mul_smul_comm, smul_smul, _root_.mul_comm, h0, one_smul,
    mul_assoc _ _ B.1]

omit h' in
/-- The sum of the translates of a matrix under a pair is a scalar. -/
theorem translateSum_self : translateSum A B A B M = (n * M.trace) • 1 := by
  obtain ⟨μ, hμ⟩ := exists_eq_smul_one h.isIrreducible (Y := translateSum A B A B M) fun x => by
    fin_cases x
    · exact h.mul_translateSum h M
    · exact h.mul_translateSum_right h M
  have h1 := congrArg Matrix.trace hμ
  have h2 : ∀ j k, (A.1 ^ j * B.1 ^ k * M * star (A.1 ^ j * B.1 ^ k)).trace = M.trace :=
    fun j k => by
      rw [trace_mul_comm, ← mul_assoc]
      have h3 := su_star_mul (A ^ j * B ^ k)
      simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow] at h3
      rw [h3, one_mul]
  simp only [translateSum_eq, trace_sum, h2, sum_const, card_range, nsmul_eq_mul, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul] at h1
  have h3 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  rw [hμ, mul_right_cancel₀ h3 (h1.symm.trans (by ring) : μ * n = n * M.trace * n)]

omit h' in
/-- **The products of powers of a Heisenberg pair span the matrices**, with coefficients given by
the trace. -/
theorem eq_sum : (n : ℂ) • M = ∑ j ∈ range n, ∑ k ∈ range n,
    (M * star (A.1 ^ j * B.1 ^ k)).trace • (A.1 ^ j * B.1 ^ k) := by
  ext p s
  have h1 : ∀ q r, ∑ j ∈ range n, ∑ k ∈ range n,
      star (A.1 ^ j * B.1 ^ k) r q * (A.1 ^ j * B.1 ^ k : Matrix (Fin n) (Fin n) ℂ) p s =
        if p = q ∧ s = r then (n : ℂ) else 0 := fun q r => by
    have h2 := congrFun (congrFun (h.translateSum_self (Matrix.single s r 1)) p) q
    have h3 : ∀ P Q : Matrix (Fin n) (Fin n) ℂ,
        (P * Matrix.single s r (1 : ℂ) * Q : Matrix (Fin n) (Fin n) ℂ) p q = Q r q * P p s :=
      fun P Q => by
        simp [Matrix.mul_apply, Matrix.single_apply, ite_and, _root_.mul_comm]
    simp only [translateSum_eq, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, h3] at h2
    rw [h2]
    by_cases hp : p = q <;> by_cases hs : s = r <;> simp [hp, hs]
  have h4 : ∀ P Q : Matrix (Fin n) (Fin n) ℂ, ((M * Q).trace • P) p s =
      ∑ q, ∑ r, M q r * (Q r q * P p s) := fun P Q => by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply, Matrix.mul_apply, sum_mul,
      mul_assoc]
  have h5 : ∀ f : ℕ → ℕ → Fin n → Fin n → ℂ, ∑ j ∈ range n, ∑ k ∈ range n, ∑ q, ∑ r, f j k q r =
      ∑ q, ∑ r, ∑ j ∈ range n, ∑ k ∈ range n, f j k q r := fun f => by
    refine ((sum_congr rfl fun j _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun q _ => ?_)
    exact (sum_congr rfl fun j _ => sum_comm).trans sum_comm
  simp only [Matrix.sum_apply, h4, h5, ← mul_sum, h1]
  simp [ite_and, _root_.mul_comm]

variable {M} in
omit h' in
/-- The elements of the Lie algebra are sums of skew-Hermitian parts of multiples of products of
powers. -/
theorem exists_skew_sum (hM : star M = -M) (h0 : M.trace = 0) :
    ∃ N : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ,
      (∀ p, IsSkewMultiple (A.1 ^ (p.1 : ℕ) * B.1 ^ (p.2 : ℕ)) (N p)) ∧ (∀ p, (N p).trace = 0) ∧
        ∑ p, N p = M := by
  set P : Fin n × Fin n → Matrix (Fin n) (Fin n) ℂ := fun p => A.1 ^ (p.1 : ℕ) * B.1 ^ (p.2 : ℕ)
  set a : Fin n × Fin n → ℂ := fun p => (2 * n : ℂ)⁻¹ * (M * star (P p)).trace
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  refine ⟨fun p => a p • P p - star (a p • P p), fun p => ⟨a p, rfl⟩, fun p => ?_, ?_⟩
  · have h1 : (a p • P p).trace = 0 := by
      rw [trace_smul, smul_eq_mul]
      by_cases hp : (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) = 0
      · simp [a, P, hp.1, hp.2, h0]
      · rcases not_and_or.1 hp with hp | hp
        · rw [h.trace_eq_zero_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hp) p.1.2),
            mul_zero]
        · rw [h.trace_eq_zero_left _ (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hp) p.2.2),
            mul_zero]
    rw [trace_sub, star_eq_conjTranspose, trace_conjTranspose, h1, star_zero, sub_zero]
  · have h1 : ∑ p, a p • P p = (2 : ℂ)⁻¹ • M := by
      have h2 := congrArg ((2 * n : ℂ)⁻¹ • ·) (h.eq_sum (M := M))
      simp only [smul_smul, smul_sum] at h2
      rw [Fintype.sum_prod_type, show (2 : ℂ)⁻¹ = (2 * n : ℂ)⁻¹ * n by field_simp, h2, sum_range]
      exact sum_congr rfl fun j _ => (sum_range fun k => ((2 * n : ℂ)⁻¹ *
        (M * star (A.1 ^ (j : ℕ) * B.1 ^ k)).trace) • (A.1 ^ (j : ℕ) * B.1 ^ k)).symm
    rw [sum_sub_distrib, ← star_sum, h1, star_smul, hM, smul_neg, sub_neg_eq_add, ← add_smul]
    norm_num

omit M

/-- Two pairs have an intertwiner that is not zero. -/
theorem exists_translateSum_ne_zero : ∃ M, translateSum A' B' A B M ≠ 0 := by
  by_contra! h0
  have h1 : ∀ p q, ∑ j ∈ range n, ∑ k ∈ range n,
      (A'.1 ^ j * B'.1 ^ k : Matrix (Fin n) (Fin n) ℂ) p p *
        star (A.1 ^ j * B.1 ^ k) q q = 0 := fun p q => by
    have h2 := congrFun (congrFun (h0 (Matrix.single p q 1)) p) q
    have h3 : ∀ P Q : Matrix (Fin n) (Fin n) ℂ,
        (P * Matrix.single p q (1 : ℂ) * Q : Matrix (Fin n) (Fin n) ℂ) p q = P p p * Q q q :=
      fun P Q => by simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    simpa only [translateSum_eq, Matrix.sum_apply, h3, Matrix.zero_apply] using h2
  have h2 : ∑ j ∈ range n, ∑ k ∈ range n, (A'.1 ^ j * B'.1 ^ k).trace *
      (star (A.1 ^ j * B.1 ^ k)).trace = 0 := by
    have h3 : ∑ p : Fin n, ∑ q : Fin n, ∑ j ∈ range n, ∑ k ∈ range n,
        (A'.1 ^ j * B'.1 ^ k : Matrix (Fin n) (Fin n) ℂ) p p * star (A.1 ^ j * B.1 ^ k) q q = 0 :=
      sum_eq_zero fun p _ => sum_eq_zero fun q _ => h1 p q
    rw [← h3]
    simp only [Matrix.trace, diag_apply, sum_mul_sum]
    refine ((sum_congr rfl fun j _ => sum_comm).trans sum_comm).trans (sum_congr rfl fun q _ => ?_)
    exact (sum_congr rfl fun j _ => sum_comm).trans sum_comm
  rw [sum_eq_single_of_mem 0 (mem_range.2 h.pos), sum_eq_single_of_mem 0 (mem_range.2 h.pos)] at h2
  · simp [h.pos.ne'] at h2
  · intro k hk hk0
    rw [h'.trace_eq_zero_left 0 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0)
      (mem_range.1 hk)), zero_mul]
  · intro j hj hj0
    refine sum_eq_zero fun k _ => ?_
    rw [h'.trace_eq_zero_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0)
      (mem_range.1 hj)), zero_mul]

open scoped ComplexOrder in
/-- **Heisenberg pairs are unique up to a simultaneous conjugation.** -/
theorem exists_conj : ∃ k : specialUnitaryGroup (Fin n) ℂ, k * A * k⁻¹ = A' ∧ k * B * k⁻¹ = B' := by
  obtain ⟨M, hM⟩ := h'.exists_translateSum_ne_zero h
  set T := translateSum A' B' A B M with hT
  have hA : A'.1 * T = T * A.1 := h'.mul_translateSum h M
  have hB : B'.1 * T = T * B.1 := h'.mul_translateSum_right h M
  have hstar : ∀ {C' C : specialUnitaryGroup (Fin n) ℂ}, C'.1 * T = T * C.1 →
      C.1 * (star T * T) = star T * T * C.1 := fun {C' C} hC => by
    have h1 : C.1 * star T = star T * C'.1 := by
      have h2 := congrArg (fun X => C.1 * star X * C'.1) hC
      simp only [StarMul.star_mul] at h2
      rw [mul_assoc, mul_assoc, su_star_mul, mul_one, ← mul_assoc, su_mul_star, one_mul] at h2
      exact h2
    rw [← mul_assoc, h1, mul_assoc, hC, mul_assoc]
  obtain ⟨c, hc⟩ := exists_eq_smul_one h.isIrreducible (Y := star T * T) fun x => by
    fin_cases x
    · exact hstar hA
    · exact hstar hB
  -- a multiple of the intertwiner lies in the group
  set r : ℝ := ∑ q, Complex.normSq (T q ⟨0, h.pos⟩)
  have hr : c = r := by
    have h1 := congrFun (congrFun hc ⟨0, h.pos⟩) ⟨0, h.pos⟩
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    rw [← h1, Complex.ofReal_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [← Complex.mul_conj, _root_.mul_comm]
    rfl
  have hr0 : r ≠ 0 := fun h0 => hM (Matrix.conjTranspose_mul_self_eq_zero.1
    (hc.trans (by rw [hr, h0, Complex.ofReal_zero, zero_smul])))
  have hdet : Complex.normSq T.det = r ^ n := by
    have h1 := congrArg det hc
    rw [det_mul, star_eq_conjTranspose, det_conjTranspose, det_smul, det_one, mul_one,
      Fintype.card_fin, hr, _root_.mul_comm, Complex.star_def, Complex.mul_conj] at h1
    exact_mod_cast h1
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq T.det⁻¹ h.pos
  have hμr : Complex.normSq μ * r = 1 := by
    refine (pow_eq_one_iff_of_nonneg (mul_nonneg (Complex.normSq_nonneg _)
      (sum_nonneg fun q _ => Complex.normSq_nonneg _)) h.pos.ne').1 ?_
    rw [_root_.mul_pow, ← map_pow, hμ, Complex.normSq_inv, hdet,
      inv_mul_cancel₀ (pow_ne_zero n hr0)]
  have hdet0 : T.det ≠ 0 := fun h0 => pow_ne_zero n hr0 (by rw [← hdet, h0, map_zero])
  have hu : star (μ • T) * (μ • T) = 1 := by
    rw [star_smul, smul_mul_smul_comm, hc, smul_smul, hr, _root_.mul_comm (star μ),
      Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, hμr, Complex.ofReal_one, one_smul]
  let k : specialUnitaryGroup (Fin n) ℂ := ⟨μ • T, mem_specialUnitaryGroup_iff.2
    ⟨mem_unitaryGroup_iff'.2 hu, by
      rw [det_smul, Fintype.card_fin, hμ, inv_mul_cancel₀ hdet0]⟩⟩
  refine ⟨k, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_), mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
  · exact (smul_mul_assoc _ _ _).trans ((congrArg _ hA.symm).trans (mul_smul_comm _ _ _).symm)
  · exact (smul_mul_assoc _ _ _).trans ((congrArg _ hB.symm).trans (mul_smul_comm _ _ _).symm)

end IsHeisenbergPair

end FurtherTheory.Faithful
