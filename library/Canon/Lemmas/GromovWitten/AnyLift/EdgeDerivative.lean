/-
The logarithmic derivative of an edge as a power series in the inverse weight.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Mathlib.FieldTheory.Differential.Basic

/-!
# The derivative of an edge in a normal weight

The edge of degree `m` is a product over the fractions `j / m`.  So its logarithmic derivative is a
power series in the inverse weight, whose coefficients are the sums of the powers of these
fractions.  The Bernoulli numbers turn it into two factors, one for each end of the edge, and a
multiple of `m`.

## Main results

* `GromovWitten.AnyLift.sum_div_pow`: the sums of the powers of the fractions.
* `GromovWitten.AnyLift.exists_derivation_edgeContribution`: the derivative of an edge.
* `GromovWitten.AnyLift.derivation_prod_edge`: the derivative of a product of edges.
-/

noncomputable section

open Finset

namespace GromovWitten.AnyLift

/-- A sum without odd terms from the third on. -/
theorem sum_range_eq_add_sum_even {f : ℕ → ℚ} (hf : ∀ i, Odd i → 1 < i → f i = 0) {k : ℕ}
    (hk : 0 < k) : ∑ i ∈ range (k + 1), f i = f 0 + f 1 + ∑ l ∈ Icc 1 (k / 2), f (2 * l) := by
  induction k, hk using Nat.le_induction with
  | base => simp [sum_range_succ]
  | succ k hk ih =>
    rw [sum_range_succ, ih, add_assoc]
    congr 1
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · rw [hf _ ⟨l, rfl⟩ (by omega), add_zero, show (2 * l + 1) / 2 = 2 * l / 2 by omega]
    · rw [show (2 * l + 1 + 1) / 2 = (2 * l + 1) / 2 + 1 by omega, ← Nat.succ_eq_add_one,
        Finset.sum_Icc_succ_top (by omega), show 2 * ((2 * l + 1) / 2 + 1) = 2 * l + 1 + 1 by omega]

/-- The sum of the powers of the fractions `j / m`, with the Bernoulli numbers of even index. -/
theorem sum_div_pow {m : ℕ} (hm : 0 < m) {k N : ℕ} (hk : k < 2 * N + 2) :
    ∑ j ∈ Ico 1 m, ((j : ℚ) / m) ^ k + (if k = 0 then 1 / 2 else 0) + 1 / 2 =
      m / (k + 1) + ∑ l ∈ Icc 1 N, bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1) *
        ((k.choose (2 * l - 1) : ℚ) - if k + 1 = 2 * l then 1 else 0) := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hz : ∀ l ∈ Icc 1 N, l ∉ Icc 1 (k / 2) →
      bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1) *
        ((k.choose (2 * l - 1) : ℚ) - if k + 1 = 2 * l then 1 else 0) = 0 := fun l hl hl' => by
    rw [mem_Icc] at hl hl'
    rcases eq_or_ne (k + 1) (2 * l) with h | h
    · rw [if_pos h, ← h, Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, sub_self, mul_zero]
    · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, sub_zero, mul_zero]
  rw [← sum_subset (Icc_subset_Icc_right (by omega : k / 2 ≤ N)) hz]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hm.ne')]
    ring
  have h0 : ∑ j ∈ Ico 1 m, ((j : ℚ) / m) ^ k = ∑ i ∈ range (k + 1),
      bernoulli i * ((k + 1).choose i) / (k + 1) * ((m : ℚ) ^ (k + 1 - i) / m ^ k) := by
    have h1 := Finset.sum_range_eq_add_Ico (fun j => ((j : ℚ) / m) ^ k) hm
    rw [Nat.cast_zero, zero_div, zero_pow hk0.ne', zero_add] at h1
    rw [← h1]
    simp only [div_pow]
    rw [← sum_div, sum_range_pow, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∀ i ≤ k, 0 < i → (m : ℚ) ^ (k + 1 - i) / m ^ k = (m : ℚ)⁻¹ ^ (i - 1) := fun i hi h => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [show i + 1 + j + 1 - (i + 1) = j + 1 by omega, Nat.add_sub_cancel, inv_pow]
    field_simp
    ring
  rw [h0, sum_range_eq_add_sum_even (fun i h h' => by rw [bernoulli_eq_zero_of_odd h h']; simp) hk0,
    if_neg hk0.ne', h2 1 hk0 one_pos]
  have hk' : (k : ℚ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h3 : ∀ l ∈ Icc 1 (k / 2), bernoulli (2 * l) * ((k + 1).choose (2 * l)) / (k + 1) *
      ((m : ℚ) ^ (k + 1 - 2 * l) / m ^ k) = bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1) *
        ((k.choose (2 * l - 1) : ℚ) - if k + 1 = 2 * l then 1 else 0) := fun l hl => by
    rw [mem_Icc] at hl
    rw [h2 _ (by omega) (by omega), if_neg (by omega), sub_zero]
    have h4 := Nat.add_one_mul_choose_eq k (2 * l - 1)
    rw [show 2 * l - 1 + 1 = 2 * l by omega] at h4
    have h5 : ((k : ℚ) + 1) * k.choose (2 * l - 1) = (k + 1).choose (2 * l) * (2 * l) := by
      exact_mod_cast h4
    have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    linear_combination -bernoulli (2 * l) * h5
  rw [sum_congr rfl h3]
  simp
  field_simp
  ring

variable {R : Type*} [CommRing R] [Algebra ℚ R] {y : R}

/-- The geometric series of `y / (1 + s y)`, up to a high power of `y`. -/
theorem pow_dvd_mul_sub_sum {v : R} {s : ℚ} (h : v * (1 + s • y) = 1) (n : ℕ) :
    y ^ (n + 1) ∣ y * v - ∑ k ∈ range n, (-s) ^ k • y ^ (k + 1) := by
  have e : ∑ k ∈ range n, (-s) ^ k • y ^ (k + 1) = y * ∑ k ∈ range n, (-s • y) ^ k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [smul_pow, mul_smul_comm, pow_succ']
  have h' := geom_sum_mul (-s • y) n
  refine ⟨(-s) ^ n • v, ?_⟩
  have h2 : y ^ (n + 1) * (-s) ^ n • v = y * v * (-s • y) ^ n := by
    rw [smul_pow, mul_smul_comm, mul_smul_comm]
    congr 1
    ring
  rw [h2, e]
  generalize ∑ k ∈ range n, (-s • y) ^ k = S at *
  generalize (-s • y) ^ n = T at *
  rw [neg_smul] at h'
  linear_combination y * S * h + y * v * h'

/-- The binomial series of the powers of `y / (1 + y)`, up to a high power of `y`. -/
theorem pow_dvd_mul_pow_sub_sum {v : R} (h : v * (1 + y) = 1) (n q : ℕ) :
    y ^ (n + 1) ∣ (y * v) ^ (q + 1) -
      ∑ k ∈ range n, ((-1) ^ (k + q) * k.choose q : ℚ) • y ^ (k + 1) := by
  induction q with
  | zero =>
    simpa using pow_dvd_mul_sub_sum (s := 1) (by rwa [one_smul]) n
  | succ q ih =>
    have h1 : ∀ n : ℕ, (1 + y) *
        ∑ k ∈ range n, ((-1) ^ (k + (q + 1)) * k.choose (q + 1) : ℚ) • y ^ (k + 1) =
        y * ∑ k ∈ range n, ((-1) ^ (k + q) * k.choose q : ℚ) • y ^ (k + 1) +
          ((-1) ^ (n + q) * n.choose (q + 1) : ℚ) • y ^ (n + 1) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, sum_range_succ, mul_add, ih, Nat.choose_succ_succ' n q]
        simp only [Algebra.smul_def]
        push_cast [map_mul, map_add, map_pow, map_neg, map_one]
        ring
    have h1 := h1 n
    generalize ∑ k ∈ range n, ((-1) ^ (k + (q + 1)) * k.choose (q + 1) : ℚ) • y ^ (k + 1) = S at *
    generalize ∑ k ∈ range n, ((-1) ^ (k + q) * k.choose q : ℚ) • y ^ (k + 1) = T at *
    have e : (y * v) ^ (q + 1 + 1) - S = y * v * ((y * v) ^ (q + 1) - T) -
        v * ((-1) ^ (n + q) * n.choose (q + 1) : ℚ) • y ^ (n + 1) := by
      linear_combination S * h - v * h1
    rw [e]
    exact dvd_sub (ih.mul_left _) ((dvd_smul_of_dvd _ dvd_rfl).mul_left _)

/-- The sum of the `y / (1 + (j / m) y)`, up to a high power of `y`. -/
theorem pow_dvd_sum_sub {v : ℚ → R} (hv : ∀ s, v s * (1 + s • y) = 1) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    y ^ (2 * N + 3) ∣ ∑ j ∈ Ico 1 m, y * v (j / m) + (1 / 2 : ℚ) • (y + y * v 1) -
      (∑ l ∈ Icc 1 N, (bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1)) •
        (y ^ (2 * l) - (y * v 1) ^ (2 * l)) +
      (m : ℚ) • ∑ k ∈ range (2 * N + 2), ((-1) ^ k / (k + 1) : ℚ) • y ^ (k + 1)) := by
  have h1 : v 1 * (1 + y) = 1 := by simpa using hv 1
  have h2 : ∑ k ∈ range (2 * N + 2), ((-1) ^ k * (∑ j ∈ Ico 1 m, ((j : ℚ) / m) ^ k +
        (if k = 0 then 1 / 2 else 0) + 1 / 2)) • y ^ (k + 1) =
      ∑ j ∈ Ico 1 m, ∑ k ∈ range (2 * N + 2), (-(j / m : ℚ)) ^ k • y ^ (k + 1) +
        (1 / 2 : ℚ) • (y + ∑ k ∈ range (2 * N + 2), (-1 : ℚ) ^ k • y ^ (k + 1)) := by
    simp only [mul_add, add_smul, sum_add_distrib, smul_add, smul_sum, smul_smul, mul_ite, mul_zero,
      ite_smul, zero_smul, sum_ite_eq', mem_range]
    rw [if_pos (by omega), sum_comm, ← add_assoc]
    refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun k _ => ?_) (by simp))
      (sum_congr rfl fun k _ => by rw [mul_comm])
    rw [← sum_smul, mul_sum]
    exact congrArg (· • _) (sum_congr rfl fun j _ => (neg_pow _ _).symm)
  have h3 : ∑ k ∈ range (2 * N + 2), ((-1) ^ k * (∑ j ∈ Ico 1 m, ((j : ℚ) / m) ^ k +
        (if k = 0 then 1 / 2 else 0) + 1 / 2)) • y ^ (k + 1) =
      ∑ l ∈ Icc 1 N, (bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1)) •
        (y ^ (2 * l) + ∑ k ∈ range (2 * N + 2),
          ((-1) ^ k * k.choose (2 * l - 1) : ℚ) • y ^ (k + 1)) +
      (m : ℚ) • ∑ k ∈ range (2 * N + 2), ((-1) ^ k / (k + 1) : ℚ) • y ^ (k + 1) := by
    have h : ∀ l ∈ Icc 1 N, y ^ (2 * l) = ∑ k ∈ range (2 * N + 2),
        ((-1) ^ k * -(if k + 1 = 2 * l then 1 else 0) : ℚ) • y ^ (k + 1) := fun l hl => by
      rw [mem_Icc] at hl
      rw [sum_eq_single (2 * l - 1) (fun k _ hk => by rw [if_neg (by omega)]; simp)
        fun h => (h (mem_range.2 (by omega))).elim, if_pos (by omega),
        Odd.neg_one_pow ⟨l - 1, by omega⟩, show 2 * l - 1 + 1 = 2 * l by omega]
      simp
    rw [sum_congr rfl fun k hk => by rw [sum_div_pow hm (mem_range.1 hk)]]
    simp only [mul_add, add_smul, sum_add_distrib, smul_sum, smul_smul]
    rw [add_comm]
    congr 1
    · simp only [mul_sum, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun l hl => ?_
      rw [h l hl, ← sum_add_distrib, smul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [← add_smul, smul_smul]
      congr 1
      ring
    · exact sum_congr rfl fun k _ => by congr 1; ring
  have e : ∑ j ∈ Ico 1 m, y * v (j / m) + (1 / 2 : ℚ) • (y + y * v 1) -
      (∑ l ∈ Icc 1 N, (bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1)) •
        (y ^ (2 * l) - (y * v 1) ^ (2 * l)) +
      (m : ℚ) • ∑ k ∈ range (2 * N + 2), ((-1) ^ k / (k + 1) : ℚ) • y ^ (k + 1)) =
    ∑ j ∈ Ico 1 m, (y * v (j / m) -
        ∑ k ∈ range (2 * N + 2), (-(j / m : ℚ)) ^ k • y ^ (k + 1)) +
      (1 / 2 : ℚ) • (y * v 1 - ∑ k ∈ range (2 * N + 2), (-1 : ℚ) ^ k • y ^ (k + 1)) +
      ∑ l ∈ Icc 1 N, (bernoulli (2 * l) / (2 * l) * (m : ℚ)⁻¹ ^ (2 * l - 1)) •
        ((y * v 1) ^ (2 * l) + ∑ k ∈ range (2 * N + 2),
          ((-1) ^ k * k.choose (2 * l - 1) : ℚ) • y ^ (k + 1)) := by
    have h := h2.symm.trans h3
    simp only [smul_add, smul_sub, sum_sub_distrib, sum_add_distrib] at h ⊢
    linear_combination h
  rw [e]
  refine dvd_add (dvd_add (dvd_sum fun j _ => pow_dvd_mul_sub_sum (hv _) _)
    (dvd_smul_of_dvd _ (pow_dvd_mul_sub_sum (hv _) _))) (dvd_sum fun l hl => dvd_smul_of_dvd _ ?_)
  have h := pow_dvd_mul_pow_sub_sum h1 (2 * N + 2) (2 * l - 1)
  rw [mem_Icc] at hl
  rw [show 2 * l - 1 + 1 = 2 * l by omega, sub_eq_add_neg, ← sum_neg_distrib] at h
  convert h using 5 with k
  rw [← neg_smul, pow_add (-1) k, Odd.neg_one_pow (n := 2 * l - 1) ⟨l - 1, by omega⟩]
  congr 1
  ring

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The derivative of an edge of the resolved conifold in the second weight. -/
theorem derivation_edgeContribution (D : Derivation ℚ K K) {a b : K} (ha : D a = 0) (hb : D b = 1)
    {m : ℕ} (h0 : ∀ j ∈ Ico 1 m, b + j / m ≠ 0) : D (edgeContribution 1 a b (-1) (-1) m) =
      (∑ j ∈ Ico 1 m, (b + j / m)⁻¹) * edgeContribution 1 a b (-1) (-1) m := by
  have : CharZero K := algebraRat.charZero K
  let _ : Differential K := ⟨D.restrictScalars ℤ⟩
  have hq : ∀ q : ℚ, D (q : K) = 0 := fun q => by
    rw [← eq_ratCast (algebraMap ℚ K), D.map_algebraMap]
  have h1 : D (∏ j ∈ Ico 1 m, (b + (j : K) / m)) =
      (∑ j ∈ Ico 1 m, (b + j / m)⁻¹) * ∏ j ∈ Ico 1 m, (b + (j : K) / m) := by
    rw [← div_eq_iff (prod_ne_zero_iff.2 h0)]
    refine (Differential.logDeriv_prod ℕ _ _ h0).trans (sum_congr rfl fun j _ => ?_)
    change D _ / _ = _
    have h := hq (j / m)
    push_cast at h
    rw [map_add, hb, h, add_zero, one_div]
  have h2 : D ((m : K)⁻¹ * ((-1) ^ m * (m : K) ^ (2 * m) / ((m.factorial : K) ^ 2 * 1 ^ (2 * m))) *
      ∏ j ∈ Ico 1 m, (a + (j : K) / m)) = 0 := by
    have h : ∀ x ∈ Algebra.adjoin ℚ {a}, D x = 0 := fun x hx =>
      Derivation.eqOn_adjoin (D1 := D) (D2 := 0) (by simpa) hx
    have h' : ∀ q : ℚ, (q : K) ∈ Algebra.adjoin ℚ {a} := fun q => by
      rw [← eq_ratCast (algebraMap ℚ K)]
      exact Subalgebra.algebraMap_mem _ q
    refine h _ (mul_mem ?_ (prod_mem fun j _ =>
      add_mem (Algebra.subset_adjoin rfl) (by simpa using h' (j / m))))
    have h := h' ((m : ℚ)⁻¹ *
      ((-1) ^ m * (m : ℚ) ^ (2 * m) / ((m.factorial : ℚ) ^ 2 * 1 ^ (2 * m))))
    push_cast at h
    exact h
  have e : Icc 1 (m - 1) = Ico 1 m := by
    ext
    simp only [mem_Icc, mem_Ico]
    omega
  simp only [edgeContribution, lineBundleFactor, show ¬ (0 : ℤ) ≤ -1 by simp, if_false, neg_neg,
    Int.toNat_one, one_mul, mul_one, e]
  rw [D.leibniz, h1, h2, smul_zero, add_zero, smul_eq_mul]
  ring

/-- **The derivative of an edge** of the resolved conifold in the second weight `b`, up to a high
power of `b⁻¹`.  The ring `O` contains `b⁻¹` and its power series that occur. -/
theorem exists_derivation_edgeContribution (D : Derivation ℚ K K) {a b : K} (ha : D a = 0)
    (hb : D b = 1) {O : Subalgebra ℚ K} (hO : b⁻¹ ∈ O) (h0 : ∀ s : ℚ, b + s ≠ 0)
    (h1 : ∀ s : ℚ, (1 + s * b⁻¹)⁻¹ ∈ O) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ c ∈ O, D (edgeContribution 1 a b (-1) (-1) m) =
      (∑ l ∈ Icc 1 N, (bernoulli (2 * l) : K) / (2 * l) * (m : K)⁻¹ ^ (2 * l - 1) *
          (b⁻¹ ^ (2 * l) - (b + 1)⁻¹ ^ (2 * l)) +
        m * ∑ k ∈ range (2 * N + 2), (-1) ^ k / (k + 1) * b⁻¹ ^ (k + 1) -
        (b⁻¹ + (b + 1)⁻¹) / 2 + c * b⁻¹ ^ (2 * N + 3)) * edgeContribution 1 a b (-1) (-1) m := by
  have : CharZero K := algebraRat.charZero K
  have hb0 : b ≠ 0 := by simpa using h0 0
  have hK : ∀ (q : ℚ) (x : K), q • x = q * x := fun q x => by
    rw [Algebra.smul_def, eq_ratCast]
  have hv : ∀ s : ℚ, b⁻¹ * (1 + s * b⁻¹)⁻¹ = (b + s)⁻¹ := fun s => by
    rw [← mul_inv, mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ hb0, mul_one]
  have hv' : ∀ s : ℚ, (⟨_, h1 s⟩ : O) * (1 + s • (⟨b⁻¹, hO⟩ : O)) = 1 := fun s => Subtype.ext <| by
    have h : (1 + s * b⁻¹) ≠ 0 := fun h => h0 s (by
      rw [show b + s = b * (1 + s * b⁻¹) by field_simp, h, mul_zero])
    simpa [hK] using inv_mul_cancel₀ h
  obtain ⟨c, hc⟩ := pow_dvd_sum_sub (y := (⟨b⁻¹, hO⟩ : O)) hv' hm N
  refine ⟨c, c.2, ?_⟩
  rw [derivation_edgeContribution D ha hb fun j _ => by simpa using h0 (j / m)]
  congr 1
  have h := congrArg (Subtype.val : O → K) hc
  simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum,
    MulMemClass.coe_mul, SubmonoidClass.coe_pow, SetLike.val_smul, hK, hv] at h
  push_cast at h ⊢
  linear_combination h

/-- **The derivative of a product of edges**, up to a high power of `b⁻¹`. -/
theorem derivation_prod_edge (D : Derivation ℚ K K) {a b : K} (ha : D a = 0) (hb : D b = 1)
    {O : Subalgebra ℚ K} (hO : b⁻¹ ∈ O) (h0 : ∀ s : ℚ, b + s ≠ 0)
    (h1 : ∀ s : ℚ, (1 + s * b⁻¹)⁻¹ ∈ O) (N : ℕ) {L : Multiset ℕ} (hL : 0 ∉ L) :
    ∃ c ∈ O, D (L.map fun m => -edgeContribution 1 a b (-1) (-1) m).prod =
      (∑ l ∈ Icc 1 N, (bernoulli (2 * l) : K) / (2 * l) *
          (L.map fun m : ℕ => (m : K)⁻¹ ^ (2 * l - 1)).sum * (b⁻¹ ^ (2 * l) - (b + 1)⁻¹ ^ (2 * l)) +
        L.sum * ∑ k ∈ range (2 * N + 2), (-1) ^ k / (k + 1) * b⁻¹ ^ (k + 1) -
        L.card * ((b⁻¹ + (b + 1)⁻¹) / 2) + c * b⁻¹ ^ (2 * N + 3)) *
      (L.map fun m => -edgeContribution 1 a b (-1) (-1) m).prod := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0, O.zero_mem, by simp⟩
  | cons m L ih =>
    rw [Multiset.mem_cons, not_or] at hL
    obtain ⟨c, hc, h⟩ := ih hL.2
    obtain ⟨c', hc', h'⟩ :=
      exists_derivation_edgeContribution D ha hb hO h0 h1 (Nat.pos_of_ne_zero (Ne.symm hL.1)) N
    refine ⟨c + c', O.add_mem hc hc', ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, D.leibniz, h, map_neg, h', smul_eq_mul, smul_eq_mul]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, mul_add, add_mul,
      sum_add_distrib]
    push_cast
    ring

end GromovWitten.AnyLift
