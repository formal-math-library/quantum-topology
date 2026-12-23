/-
Adic completeness with respect to a principal ideal, and sums of power-series-like families.
-/
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Completeness for a principal ideal and sums of series

For an element `h` of a commutative ring `R` and an `R`-module `M`, the submodule
`(Ideal.span {h}) ^ n • ⊤` of `M` is the set of multiples `h ^ n • y`.  The first part of this
file rewrites Mathlib's `IsHausdorff` and `IsPrecomplete` for the ideal `Ideal.span {h}` in
these terms: `M` is precomplete exactly when every series `∑ h ^ i • b i` has a limit.

The second part defines the sum `Hadic.hsum h b = ∑ h ^ n • b n` of a sequence `b : ℕ → M` in a
complete module, the unique element that is congruent to the `n`-th partial sum modulo `h ^ n`
for every `n`, and proves its basic algebra: linearity, compatibility with linear maps, the
shift rule and the Cauchy product formula.
-/

namespace Hadic

open Finset

section Complete

variable {R : Type*} [CommRing R] (h : R) {M : Type*} [AddCommGroup M] [Module R M]

/-- Membership in `(h) ^ n • M`: being a multiple of `h ^ n`. -/
theorem mem_span_pow_smul_top {n : ℕ} {x : M} :
    x ∈ (Ideal.span {h} ^ n • ⊤ : Submodule R M) ↔ ∃ y : M, x = h ^ n • y := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, Submodule.mem_top, rfl⟩

/-- Congruence modulo `(h) ^ n • M`: the difference is a multiple of `h ^ n`. -/
theorem smodEq_span_pow_iff {n : ℕ} {x y : M} :
    x ≡ y [SMOD (Ideal.span {h} ^ n • ⊤ : Submodule R M)] ↔ ∃ z : M, x - y = h ^ n • z := by
  rw [SModEq.sub_mem, mem_span_pow_smul_top]

/-- A module is Hausdorff for the ideal `(h)` iff only `0` is divisible by all powers of `h`. -/
theorem isHausdorff_span_iff :
    IsHausdorff (Ideal.span {h}) M ↔ ∀ x : M, (∀ n : ℕ, ∃ y : M, x = h ^ n • y) → x = 0 := by
  rw [isHausdorff_iff]
  refine forall_congr' fun x => imp_congr (forall_congr' fun n => ?_) Iff.rfl
  rw [SModEq.zero, mem_span_pow_smul_top]

/-- The partial sums of `∑ h ^ i • b i` differ by multiples of the relevant power of `h`. -/
theorem exists_partialSum_sub (b : ℕ → M) {m n : ℕ} (hmn : m ≤ n) :
    ∃ z : M, ∑ i ∈ range n, h ^ i • b i - ∑ i ∈ range m, h ^ i • b i = h ^ m • z := by
  refine ⟨∑ i ∈ range (n - m), h ^ i • b (m + i), ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [sum_range_add, add_sub_cancel_left, Nat.add_sub_cancel_left, smul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add, mul_smul]

/-- A module is precomplete for the ideal `(h)` iff every series `∑ h ^ i • b i` has a limit
`L`: for every `n`, `L` differs from the `n`-th partial sum by a multiple of `h ^ n`. -/
theorem isPrecomplete_span_iff :
    IsPrecomplete (Ideal.span {h}) M ↔
      ∀ b : ℕ → M, ∃ L : M, ∀ n : ℕ, ∃ y : M, L - ∑ i ∈ range n, h ^ i • b i = h ^ n • y := by
  constructor
  · intro hM b
    obtain ⟨L, hL⟩ := hM.prec (f := fun n => ∑ i ∈ range n, h ^ i • b i) (fun {m n} hmn =>
      SModEq.symm ((smodEq_span_pow_iff h).2 (exists_partialSum_sub h b hmn)))
    exact ⟨L, fun n => (smodEq_span_pow_iff h).1 (hL n).symm⟩
  · intro hM
    refine ⟨fun f hf => ?_⟩
    have key : ∀ i : ℕ, ∃ z : M, f (i + 1) - f i = h ^ i • z := fun i =>
      (smodEq_span_pow_iff h).1 (hf (Nat.le_succ i)).symm
    choose b hb using key
    obtain ⟨L, hL⟩ := hM b
    have tel : ∀ n : ℕ, ∑ i ∈ range n, h ^ i • b i = f n - f 0 := fun n => by
      rw [← Finset.sum_range_sub f n]
      exact sum_congr rfl fun i _ => (hb i).symm
    refine ⟨L + f 0, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    rw [smodEq_span_pow_iff]
    refine ⟨-y, ?_⟩
    rw [smul_neg, ← hy, tel n]
    abel

/-- In a precomplete module every series `∑ h ^ i • b i` has a limit. -/
theorem exists_seriesLimit [IsPrecomplete (Ideal.span {h}) M] (b : ℕ → M) :
    ∃ L : M, ∀ n : ℕ, ∃ y : M, L - ∑ i ∈ range n, h ^ i • b i = h ^ n • y :=
  (isPrecomplete_span_iff h).1 inferInstance b

/-- In a Hausdorff module the limit of a series `∑ h ^ i • b i` is unique. -/
theorem seriesLimit_unique [IsHausdorff (Ideal.span {h}) M] (b : ℕ → M) {L L' : M}
    (hL : ∀ n : ℕ, ∃ y : M, L - ∑ i ∈ range n, h ^ i • b i = h ^ n • y)
    (hL' : ∀ n : ℕ, ∃ y : M, L' - ∑ i ∈ range n, h ^ i • b i = h ^ n • y) : L = L' := by
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff h).1 inferInstance _ fun n => ?_
  obtain ⟨y, hy⟩ := hL n
  obtain ⟨y', hy'⟩ := hL' n
  refine ⟨y - y', ?_⟩
  rw [smul_sub, ← hy, ← hy']
  abel

end Complete

section Sum

variable {R : Type*} [CommRing R] (h : R)

section Module

variable {M : Type*} [AddCommGroup M] [Module R M] [IsAdicComplete (Ideal.span {h}) M]

/-- In a module that is complete for the ideal `(h)` every series `∑ h ^ i • b i` has a limit:
an element whose difference with the `n`-th partial sum is a multiple of `h ^ n` for every
`n`. -/
theorem exists_hsum (b : ℕ → M) :
    ∃ L : M, ∀ n : ℕ, ∃ y : M, L - ∑ i ∈ range n, h ^ i • b i = h ^ n • y :=
  exists_seriesLimit h b

/-- The sum `∑ h ^ n • b n` of a power-series-like family in a module that is complete for the
ideal `(h)`: the element whose difference with the `n`-th partial sum is a multiple of `h ^ n`
for every `n`. It exists by precompleteness (`Hadic.exists_hsum`) and is unique by
separatedness (`Hadic.hsum_eq`). -/
noncomputable def hsum (b : ℕ → M) : M :=
  Classical.choose
    (exists_hsum h b : ∃ L : M, ∀ n : ℕ, ∃ y : M, L - ∑ i ∈ range n, h ^ i • b i = h ^ n • y)

/-- The defining property of `hsum`. -/
theorem hsum_spec (b : ℕ → M) (n : ℕ) :
    ∃ y : M, hsum h b - ∑ i ∈ range n, h ^ i • b i = h ^ n • y :=
  Classical.choose_spec (exists_hsum h b) n

/-- Uniqueness: an element with the defining property of the sum is the sum. -/
theorem hsum_eq (b : ℕ → M) {L : M}
    (hL : ∀ n : ℕ, ∃ y : M, L - ∑ i ∈ range n, h ^ i • b i = h ^ n • y) : hsum h b = L :=
  seriesLimit_unique h b (hsum_spec h b) hL

/-- The sum of the zero family is zero. -/
@[simp]
theorem hsum_zero : hsum h (fun _ => (0 : M)) = 0 :=
  hsum_eq h _ fun n => ⟨0, by simp⟩

/-- The sum is additive. -/
theorem hsum_add (a b : ℕ → M) : hsum h (fun n => a n + b n) = hsum h a + hsum h b := by
  refine hsum_eq h _ fun n => ?_
  obtain ⟨y, hy⟩ := hsum_spec h a n
  obtain ⟨z, hz⟩ := hsum_spec h b n
  refine ⟨y + z, ?_⟩
  rw [smul_add, ← hy, ← hz]
  simp only [smul_add, sum_add_distrib]
  abel

/-- The sum commutes with scalar multiplication. -/
theorem hsum_smul (r : R) (b : ℕ → M) : hsum h (fun n => r • b n) = r • hsum h b := by
  refine hsum_eq h _ fun n => ?_
  obtain ⟨y, hy⟩ := hsum_spec h b n
  refine ⟨r • y, ?_⟩
  rw [smul_comm, ← hy, smul_sub, smul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => smul_comm _ _ _)

/-- A linear map between complete modules commutes with sums. -/
theorem map_hsum {N : Type*} [AddCommGroup N] [Module R N] [IsAdicComplete (Ideal.span {h}) N]
    (f : M →ₗ[R] N) (b : ℕ → M) : f (hsum h b) = hsum h (fun n => f (b n)) := by
  refine (hsum_eq h _ fun n => ?_).symm
  obtain ⟨y, hy⟩ := hsum_spec h b n
  refine ⟨f y, ?_⟩
  rw [← map_smul, ← hy, map_sub, map_sum]
  simp only [map_smul]

/-- Shift rule: `∑ h ^ n • b n = b 0 + h • ∑ h ^ n • b (n + 1)`. -/
theorem hsum_succ (b : ℕ → M) : hsum h b = b 0 + h • hsum h (fun n => b (n + 1)) := by
  refine hsum_eq h _ fun n => ?_
  cases n with
  | zero => exact ⟨b 0 + h • hsum h (fun n => b (n + 1)), by simp⟩
  | succ n =>
    obtain ⟨y, hy⟩ := hsum_spec h (fun n => b (n + 1)) n
    refine ⟨y, ?_⟩
    rw [pow_succ', mul_smul, ← hy, sum_range_succ', smul_sub, smul_sum]
    simp only [pow_succ', mul_smul, pow_zero, one_smul]
    abel

/-- A family with only its term of index `0` has that term as its sum. -/
theorem hsum_single (x : M) : hsum h (fun n => if n = 0 then x else 0) = x := by
  rw [hsum_succ]
  simp

/-- Two families with equal terms have equal sums. -/
theorem hsum_congr {a b : ℕ → M} (hab : ∀ n, a n = b n) : hsum h a = hsum h b :=
  congrArg _ (funext hab)

end Module

section Algebra

variable {A : Type*} [Ring A] [Algebra R A] [IsAdicComplete (Ideal.span {h}) A]

/-- Left multiplication commutes with sums. -/
theorem mul_hsum (x : A) (b : ℕ → A) : x * hsum h b = hsum h (fun n => x * b n) :=
  map_hsum h (LinearMap.mulLeft R x) b

/-- Right multiplication commutes with sums. -/
theorem hsum_mul (b : ℕ → A) (x : A) : hsum h b * x = hsum h (fun n => b n * x) :=
  map_hsum h (LinearMap.mulRight R x) b

/-- Cauchy product, truncated: the product of two sums is congruent modulo `h ^ n` to the
`n`-th partial sum of the Cauchy product family. -/
theorem exists_hsum_mul_hsum_sub (n : ℕ) : ∀ a b : ℕ → A, ∃ z : A,
    hsum h a * hsum h b -
      ∑ m ∈ range n, h ^ m • ∑ p ∈ antidiagonal m, a p.1 * b p.2 = h ^ n • z := by
  induction n with
  | zero => exact fun a b => ⟨hsum h a * hsum h b, by simp⟩
  | succ n ih =>
    intro a b
    obtain ⟨z, hz⟩ := ih (fun n => a (n + 1)) b
    obtain ⟨y, hy⟩ := hsum_spec h b (n + 1)
    refine ⟨a 0 * y + z, ?_⟩
    have e1 : hsum h a * hsum h b =
        a 0 * hsum h b + h • (hsum h (fun n => a (n + 1)) * hsum h b) := by
      conv_lhs => rw [hsum_succ h a]
      rw [add_mul, smul_mul_assoc]
    have t1 : ∀ k : ℕ, h ^ (k + 1) • ∑ p ∈ antidiagonal (k + 1), a p.1 * b p.2 =
        a 0 * h ^ (k + 1) • b (k + 1) +
          h • h ^ k • ∑ p ∈ antidiagonal k, a (p.1 + 1) * b p.2 := fun k => by
      rw [Nat.sum_antidiagonal_succ, smul_add, mul_smul_comm, pow_succ', mul_smul, mul_smul]
    have e2 : ∑ m ∈ range (n + 1), h ^ m • ∑ p ∈ antidiagonal m, a p.1 * b p.2 =
        a 0 * ∑ i ∈ range (n + 1), h ^ i • b i +
          h • ∑ m ∈ range n, h ^ m • ∑ p ∈ antidiagonal m, a (p.1 + 1) * b p.2 := by
      rw [sum_range_succ', sum_range_succ' (fun i => h ^ i • b i), mul_add, mul_sum,
        smul_sum (r := h) (s := range n)]
      simp only [t1, sum_add_distrib, pow_zero, one_smul, Nat.antidiagonal_zero, sum_singleton]
      abel
    rw [e1, e2]
    have e3 : hsum h b = ∑ i ∈ range (n + 1), h ^ i • b i + h ^ (n + 1) • y := by
      rw [← hy]; abel
    have e4 : hsum h (fun n => a (n + 1)) * hsum h b =
        ∑ m ∈ range n, h ^ m • ∑ p ∈ antidiagonal m, a (p.1 + 1) * b p.2 + h ^ n • z := by
      rw [← hz]; abel
    rw [e4]
    conv_lhs => rw [e3]
    rw [mul_add, mul_smul_comm, smul_add, smul_add, pow_succ', mul_smul, mul_smul]
    abel

/-- Cauchy product formula: `(∑ h ^ n • a n) * (∑ h ^ n • b n) = ∑ h ^ n • c n` with
`c n = ∑_{i + j = n} a i * b j`. -/
theorem hsum_mul_hsum (a b : ℕ → A) :
    hsum h a * hsum h b = hsum h (fun n => ∑ p ∈ antidiagonal n, a p.1 * b p.2) :=
  (hsum_eq h _ fun n => exists_hsum_mul_hsum_sub h n a b).symm

end Algebra

end Sum

end Hadic
