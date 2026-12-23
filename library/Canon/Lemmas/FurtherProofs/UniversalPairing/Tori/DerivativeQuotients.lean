/-
Finite quotients from the first order deformations of a group of matrices.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.LinearQuotients
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Finite quotients from first order deformations

Let `A s` be representations of a finitely generated group `H` in `PSL(2, ℂ)`, given by matrices
that depend differentiably on `s` near `0`.  The matrices `A s g ⊗ A s g` and their derivatives at
`0` form a linear representation of `H`, in which the elements that are unipotent at `s = 0` stay
unipotent, and on which the derivatives of the squared traces are a linear class function.  So an
element whose squared trace changes to first order is not conjugate to those whose squared traces do
not, in finite quotients of `H` at almost all primes.

## Main results

* `UniversalPairing.exists_quotient_of_hasDerivAt`
-/

open Matrix Filter Topology
open scoped Kronecker MatrixGroups

namespace UniversalPairing

theorem neg_kronecker_neg (B : Matrix (Fin 2) (Fin 2) ℂ) : (-B) ⊗ₖ (-B) = B ⊗ₖ B := by
  ext
  simp [kroneckerMap]

/-- A parabolic matrix of determinant one has a unipotent Kronecker square. -/
theorem kronecker_sub_one_pow (B : SL(2, ℂ)) (hB : B.1.trace ^ 2 = 4) :
    (B.1 ⊗ₖ B.1 - 1) ^ 3 = 0 := by
  wlog h : B.1.trace = 2 generalizing B
  · have h' : (-B).1.trace = 2 := by
      rw [SpecialLinearGroup.coe_neg, trace_neg]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hB.trans (by norm_num : (4 : ℂ) = 2 ^ 2)) with h' | h'
      · exact absurd h' h
      · rw [h', neg_neg]
    have := this (-B) (by rw [h']; norm_num) h'
    rwa [SpecialLinearGroup.coe_neg, neg_kronecker_neg] at this
  · set N : Matrix (Fin 2) (Fin 2) ℂ := B.1 - 1 with hN
    have hNN : N * N = 0 := by
      have h1 := B.1.aeval_self_charpoly
      rw [charpoly_fin_two, h, B.2] at h1
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X,
        map_one, map_ofNat] at h1
      rw [hN, ← h1]
      noncomm_ring
    have hB1 : B.1 = 1 + N := by rw [hN]; abel
    set u : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := N ⊗ₖ 1
    set v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ N
    have hu : u * u = 0 := by
      rw [← mul_kronecker_mul, hNN, zero_kronecker]
    have hv : v * v = 0 := by
      rw [← mul_kronecker_mul, hNN, kronecker_zero]
    have huv : v * u = u * v := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
    have hw : B.1 ⊗ₖ B.1 - 1 = u + v + u * v := by
      have h1 : B.1 ⊗ₖ B.1 = (1 + u) * (1 + v) := by
        rw [hB1, ← one_kronecker_one, ← add_kronecker, ← kronecker_add, ← mul_kronecker_mul,
          mul_one, one_mul]
      rw [h1]
      noncomm_ring
    have h2 : (u + v + u * v) * (u + v + u * v) = 2 • (u * v) := by
      have e1 : u * v * u = 0 := by rw [mul_assoc, huv, ← mul_assoc, hu, zero_mul]
      have e2 : u * v * v = 0 := by rw [mul_assoc, hv, mul_zero]
      have e3 : u * (u * v) = 0 := by rw [← mul_assoc, hu, zero_mul]
      have e4 : v * (u * v) = 0 := by rw [← mul_assoc, huv, e2]
      simp only [mul_add, add_mul, hu, hv, huv, e1, e2, e3, e4, mul_assoc u v, mul_zero, add_zero,
        zero_add, two_smul]
    rw [hw, pow_succ, sq, h2, smul_mul_assoc, mul_add, mul_add, mul_assoc u v u, huv, ← mul_assoc,
      hu, zero_mul, mul_assoc u v v, hv, mul_zero, mul_assoc u v (u * v), ← mul_assoc v u v, huv,
      mul_assoc u v v, hv, mul_zero, mul_zero, add_zero, add_zero, smul_zero]

/-- What commutes with a parabolic matrix up to sign is parabolic. -/
theorem trace_sq_eq_four {B M : SL(2, ℂ)} (hM : M.1.trace = 2) (hM1 : M ≠ 1)
    (h : B * M = M * B ∨ B * M = -(M * B)) : B.1.trace ^ 2 = 4 := by
  have hB := B.det_coe
  have hd := M.det_coe
  have h' : B.1 * M.1 = M.1 * B.1 := by
    rcases h with h | h
    · exact congrArg Subtype.val h
    · have h1 : (B * M * B⁻¹).1.trace = -M.1.trace := by
        rw [h, neg_mul, SpecialLinearGroup.coe_neg, trace_neg, mul_assoc M, mul_inv_cancel, mul_one]
      rw [SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
        inv_mul_cancel_left, hM] at h1
      norm_num at h1
  rw [det_fin_two] at hB hd
  rw [trace_fin_two] at hM ⊢
  have h0 := congrFun (congrFun h' 0) 0
  have h1 := congrFun (congrFun h' 0) 1
  have h2 := congrFun (congrFun h' 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at h0 h1 h2
  by_cases hq : M.1 0 1 = 0
  · by_cases hr : M.1 1 0 = 0
    · have hm : M.1 0 0 = 1 := by
        rw [← sub_eq_zero]
        refine pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ?_
        linear_combination M.1 0 0 * hM - hd - M.1 1 0 * hq
      refine absurd (Subtype.ext ?_) hM1
      ext i j
      fin_cases i <;> fin_cases j
      · exact hm
      · exact hq
      · exact hr
      · exact add_left_cancel (hM.trans (by rw [hm]; norm_num : (2 : ℂ) = M.1 0 0 + 1))
    · refine mul_left_cancel₀ (pow_ne_zero 2 hr) ?_
      linear_combination 4 * M.1 1 0 ^ 2 * hB -
        (M.1 1 0 * (B.1 0 0 - B.1 1 1) + B.1 1 0 * (M.1 0 0 - M.1 1 1)) * h2 +
        4 * B.1 1 0 * M.1 1 0 * h0 + B.1 1 0 ^ 2 * (M.1 0 0 + M.1 1 1 + 2) * hM -
        4 * B.1 1 0 ^ 2 * hd
  · refine mul_left_cancel₀ (pow_ne_zero 2 hq) ?_
    linear_combination 4 * M.1 0 1 ^ 2 * hB +
      (M.1 0 1 * (B.1 0 0 - B.1 1 1) + B.1 0 1 * (M.1 0 0 - M.1 1 1)) * h1 -
      4 * B.1 0 1 * M.1 0 1 * h0 + B.1 0 1 ^ 2 * (M.1 0 0 + M.1 1 1 + 2) * hM -
      4 * B.1 0 1 ^ 2 * hd

/-- Block triangular matrices with the same nilpotent block on the diagonal are nilpotent. -/
theorem fromBlocks_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    {N : Matrix n n R} {k : ℕ} (hN : N ^ k = 0) (D : Matrix n n R) :
    (fromBlocks N D 0 N) ^ (k + k) = 0 := by
  have h : ∀ k : ℕ, ∃ E, (fromBlocks N D 0 N) ^ k = fromBlocks (N ^ k) E 0 (N ^ k) := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨E, hE⟩ := ih
      exact ⟨N ^ k * D + E * N, by
        rw [pow_succ, hE, fromBlocks_multiply, pow_succ]
        simp⟩
  obtain ⟨E, hE⟩ := h k
  rw [pow_add, hE, hN, fromBlocks_multiply]
  simp

variable {H : Type*} [Group H] {A : ℂ → H → SL(2, ℂ)}

/-- An element whose squared trace changes to first order, in a family of projective
representations, is not conjugate to elements whose squared traces do not, in finite quotients at
almost all primes, in which parabolic elements have order dividing the prime. -/
theorem exists_quotient_of_hasDerivAt [Group.FG H]
    (hA : ∀ᶠ s in 𝓝 0, ∀ g h, A s (g * h) = A s g * A s h ∨ A s (g * h) = -(A s g * A s h))
    (hd : ∀ g i j, DifferentiableAt ℂ (fun s => (A s g).1 i j) 0) {x : H} {c : ℂ}
    (hx : HasDerivAt (fun s => (A s x).1.trace ^ 2) c 0) (hc : c ≠ 0) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup H, K.Normal ∧ K.FiniteIndex ∧
      (∀ g, (A 0 g).1.trace ^ 2 = 4 → g ^ p ∈ K) ∧
      ∀ y, HasDerivAt (fun s => (A s y).1.trace ^ 2) 0 0 → ∀ g, g * y * g⁻¹ * x⁻¹ ∉ K := by
  let f : ℂ → H → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun s g => (A s g).1 ⊗ₖ (A s g).1
  let D : H → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun g i j => deriv (fun s => f s g i j) 0
  have hmul : ∀ᶠ s in 𝓝 0, ∀ g h, f s (g * h) = f s g * f s h := by
    filter_upwards [hA] with s hs g h
    simp only [f]
    rw [← mul_kronecker_mul]
    rcases hs g h with h' | h' <;> rw [h']
    · rfl
    · rw [SpecialLinearGroup.coe_neg, neg_kronecker_neg, SpecialLinearGroup.coe_mul]
  have hone : ∀ᶠ s in 𝓝 0, f s 1 = 1 := by
    filter_upwards [hA] with s hs
    simp only [f]
    rcases hs 1 1 with h | h
    · rw [mul_one, left_eq_mul] at h
      rw [h, SpecialLinearGroup.coe_one, one_kronecker_one]
    · rw [mul_one, ← mul_neg, left_eq_mul, neg_eq_iff_eq_neg] at h
      rw [h, SpecialLinearGroup.coe_neg, neg_kronecker_neg, SpecialLinearGroup.coe_one,
        one_kronecker_one]
  have hD : ∀ g i j, HasDerivAt (fun s => f s g i j) (D g i j) 0 := fun g i j =>
    ((hd g i.1 j.1).mul (hd g i.2 j.2)).hasDerivAt
  have htr : ∀ g, HasDerivAt (fun s => (f s g).trace) (D g).trace 0 := fun g =>
    .fun_sum fun i _ => hD g i i
  have hconj : ∀ g h, (D (g * h * g⁻¹)).trace = (D h).trace := fun g h =>
    (htr _).unique ((htr h).congr_of_eventuallyEq (by
      filter_upwards [hmul, hone] with s hs hs1
      rw [hs, hs, trace_mul_cycle, ← hs, inv_mul_cancel, hs1, one_mul]))
  have htr' : ∀ {g c}, HasDerivAt (fun s => (A s g).1.trace ^ 2) c 0 → (D g).trace = c :=
    fun {g c} hc => (htr g).unique (hc.congr_of_eventuallyEq (.of_forall fun s => by
      simp only [f]
      rw [trace_kronecker, sq]))
  let F : H →* Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℂ :=
    { toFun g := fromBlocks (f 0 g) (D g) 0 (f 0 g)
      map_one' := by
        have h : D 1 = 0 := by
          ext i j
          refine (hD 1 i j).unique ((hasDerivAt_const (0 : ℂ)
            ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) i j)).congr_of_eventuallyEq ?_)
          filter_upwards [hone] with s hs
          rw [hs]
        rw [hone.self_of_nhds, h, fromBlocks_one]
      map_mul' g h := by
        have h' : D (g * h) = f 0 g * D h + D g * f 0 h := by
          ext i j
          refine (hD _ i j).unique (HasDerivAt.congr_of_eventuallyEq
            (f := fun s => ∑ k, f s g i k * f s h k j) ?_ ?_)
          · rw [Matrix.add_apply, mul_apply, mul_apply, ← Finset.sum_add_distrib]
            refine .fun_sum fun k _ => ((hD g i k).mul (hD h k j)).congr_deriv (add_comm _ _)
          · filter_upwards [hmul] with s hs
            rw [hs, mul_apply]
        rw [fromBlocks_multiply, hmul.self_of_nhds, h']
        simp }
  let t : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℂ →ₗ[ℂ]
      ℂ :=
    { toFun M := M.toBlocks₁₂.trace
      map_add' M M' := trace_add M.toBlocks₁₂ M'.toBlocks₁₂
      map_smul' c M := trace_smul c M.toBlocks₁₂ }
  have htF : ∀ g, t (F g) = (D g).trace := fun g =>
    congrArg Matrix.trace (toBlocks_fromBlocks₁₂ (f 0 g) (D g) 0 (f 0 g))
  obtain ⟨N, hN⟩ := exists_quotient_not_conj F t (fun g h => by rw [htF, htF, hconj])
    (x := x) (c := 0) (by rwa [htF, htr' hx]) (3 + 3)
  refine ⟨N, fun p hp hNp => ?_⟩
  obtain ⟨K, hK, hK', hu, hxy⟩ := hN p hp hNp
  refine ⟨K, hK, hK', fun g hg => hu g ?_, fun y hy => hxy y (by rw [htF, htr' hy])⟩
  have h : F g - 1 = fromBlocks (f 0 g - 1) (D g) 0 (f 0 g - 1) := by
    rw [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg]
    change fromBlocks (f 0 g) (D g) 0 (f 0 g) + _ = _
    rw [fromBlocks_add, neg_zero, add_zero, zero_add, ← sub_eq_add_neg]
  rw [h]
  exact fromBlocks_pow_eq_zero (kronecker_sub_one_pow (A 0 g) hg) _

/-- The traces of powers of a matrix of determinant one satisfy a recursion. -/
theorem trace_pow_add_two (B : SL(2, ℂ)) (k : ℕ) :
    (B ^ (k + 2)).1.trace = B.1.trace * (B ^ (k + 1)).1.trace - (B ^ k).1.trace := by
  have h := B.1.aeval_self_charpoly
  rw [charpoly_fin_two, B.2] at h
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, map_one, Polynomial.aeval_C,
    ← Algebra.smul_def] at h
  have h' : B.1 ^ (k + 2) = B.1.trace • B.1 ^ (k + 1) - B.1 ^ k := by
    rw [pow_add, ← sub_eq_zero]
    calc _ = B.1 ^ k * (B.1 ^ 2 - B.1.trace • B.1 + 1) := by
          rw [mul_add, mul_sub, mul_smul_comm, ← pow_succ, mul_one]
          abel
      _ = 0 := by rw [h, mul_zero]
  rw [SpecialLinearGroup.coe_pow, h', trace_sub, trace_smul, smul_eq_mul,
    SpecialLinearGroup.coe_pow, SpecialLinearGroup.coe_pow]

/-- The traces of the powers of matrices that are parabolic at `0`, and whose own traces change
with speed `c`, change with speed `k ^ 2 * c`. -/
theorem hasDerivAt_trace_pow {B : ℂ → SL(2, ℂ)} {c : ℂ}
    (hB : HasDerivAt (fun s => (B s).1.trace) c 0) (h0 : (B 0).1.trace = 2) (k : ℕ) :
    HasDerivAt (fun s => (B s ^ k).1.trace) (k ^ 2 * c) 0 ∧ (B 0 ^ k).1.trace = 2 := by
  induction k using Nat.twoStepInduction with
  | zero => simpa using hasDerivAt_const (0 : ℂ) (2 : ℂ)
  | one => simpa using ⟨hB, h0⟩
  | more k ih₁ ih₂ =>
    simp only [trace_pow_add_two]
    refine ⟨((hB.mul ih₂.1).sub ih₁.1).congr_deriv ?_, ?_⟩
    · rw [h0, ih₂.2]
      push_cast
      ring
    · rw [h0, ih₁.2, ih₂.2]
      norm_num

/-- The squared traces of the powers of an element that is parabolic at `0`. -/
theorem hasDerivAt_trace_pow_sq
    (hA : ∀ᶠ s in 𝓝 0, ∀ g h, A s (g * h) = A s g * A s h ∨ A s (g * h) = -(A s g * A s h))
    {x : H} {c : ℂ} (hx : HasDerivAt (fun s => (A s x).1.trace) c 0) (h0 : (A 0 x).1.trace = 2)
    (k : ℕ) : HasDerivAt (fun s => (A s (x ^ k)).1.trace ^ 2) (4 * k ^ 2 * c) 0 := by
  obtain ⟨h₁, h₂⟩ := hasDerivAt_trace_pow hx h0 k
  refine ((h₁.pow 2).congr_deriv (by rw [h₂]; push_cast; ring)).congr_of_eventuallyEq ?_
  filter_upwards [hA] with s hs
  have h : A s (x ^ k) = A s x ^ k ∨ A s (x ^ k) = -(A s x ^ k) := by
    clear h₁ h₂
    induction k with
    | zero =>
      rcases hs 1 1 with h | h
      · rw [mul_one, left_eq_mul] at h
        simp [h]
      · rw [mul_one, ← mul_neg, left_eq_mul, neg_eq_iff_eq_neg] at h
        simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ]
      rcases hs (x ^ k) x with h | h <;> rcases ih with h' | h' <;> simp [h, h']
  rcases h with h | h <;> simp [h, SpecialLinearGroup.coe_neg]

end UniversalPairing
