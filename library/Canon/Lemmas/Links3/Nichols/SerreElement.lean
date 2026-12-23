/-
Skew derivatives of the quantum Serre elements of the free algebra.
-/
import Canon.Lemmas.Links3.Nichols.Ideal
import Canon.Published3.QuantumGroup.IteratedQCommutator

/-!
# The quantum Serre elements in the Nichols algebra

For a braiding of diagonal type with the matrix `q`, the element `(ad_c x_i)^n (x_j)` of the free
algebra has only one skew derivative that can be different from zero, a multiple of `x_i ^ n`.  It
vanishes when `q i i ^ m * q i j * q j i = 1` for some `m < n`, and then the element lies in the
ideal of the Nichols algebra.

## Main results

* `Published3.Links.SerreElement.rightDerivation_serreElement`: the skew derivatives.
* `Published3.Links.SerreElement.serreElement_mem_nicholsIdeal_iff`: when the element vanishes in
  the Nichols algebra.
-/

namespace Published3.Links.SerreElement

open FreeAlgebra Nichols _root_.Published3.QuantumGroup

variable {k I : Type*} [Field k] (q : I → I → kˣ) (i j : I)

/-- The element `(ad_c x_i)^n (x_j)` of the free algebra, for the braiding with the matrix `q`. -/
abbrev serreElement (n : ℕ) : FreeAlgebra k I :=
  iteratedQCommutator (q i i : k) (q i j) (ι k i) (ι k j) n

theorem serreElement_succ (n : ℕ) : serreElement q i j (n + 1) = ι k i * serreElement q i j n -
    ((q i j : k) * (q i i : k) ^ n) • (serreElement q i j n * ι k i) :=
  rfl

theorem rescale_serreElement (c : I → kˣ) (n : ℕ) :
    rescale c (serreElement q i j n) = ((c i : k) ^ n * c j) • serreElement q i j n := by
  induction n with
  | zero => simp [serreElement, iteratedQCommutator]
  | succ n ih =>
    rw [serreElement_succ, map_sub, map_smul, map_mul, map_mul, ih, rescale_ι]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    congr 2 <;> ring

theorem algebraMapInv_serreElement (n : ℕ) : algebraMapInv (serreElement q i j n) = 0 := by
  induction n with
  | zero => simp [serreElement, iteratedQCommutator, algebraMapInv]
  | succ n ih => simp [serreElement_succ, ih]

variable {i j} [DecidableEq I]

/-- The skew derivative at `j` of an iterated commutator of `x_i` and `x_j`. -/
theorem rightDerivation_iteratedQCommutator (h : i ≠ j) (p r : k) (n : ℕ) :
    rightDerivation q j (iteratedQCommutator p r (ι k i) (ι k j) n) =
      (∏ m ∈ Finset.range n, (1 - p ^ m * (r * q j i))) • ι k i ^ n := by
  induction n with
  | zero => simp [iteratedQCommutator]
  | succ n ih =>
    have hs : iteratedQCommutator p r (ι k i) (ι k j) (n + 1) =
        ι k i * iteratedQCommutator p r (ι k i) (ι k j) n -
          (r * p ^ n) • (iteratedQCommutator p r (ι k i) (ι k j) n * ι k i) := rfl
    rw [hs, map_sub, map_smul, rightDerivation_mul, rightDerivation_mul, ih, rescale_ι,
      rightDerivation_ι, if_neg (Ne.symm h), Finset.prod_range_succ]
    simp only [mul_zero, zero_mul, zero_add, add_zero, mul_smul_comm, smul_mul_assoc, smul_smul,
      ← pow_succ, ← pow_succ', ← sub_smul]
    congr 1
    ring

/-- The skew derivatives of `(ad_c x_i)^n (x_j)`: only that at `j` can be different from zero. -/
theorem rightDerivation_serreElement (h : i ≠ j) (l : I) (n : ℕ) :
    rightDerivation q l (serreElement q i j n) = if l = j then
      (∏ m ∈ Finset.range n, (1 - (q i i : k) ^ m * (q i j * q j i))) • ι k i ^ n else 0 := by
  split_ifs with hlj
  · rw [hlj, rightDerivation_iteratedQCommutator q h]
  induction n with
  | zero => simp [serreElement, iteratedQCommutator, hlj]
  | succ n ih =>
    rw [serreElement_succ, map_sub, map_smul, rightDerivation_mul, rightDerivation_mul, ih,
      rescale_serreElement, rescale_ι, rightDerivation_ι]
    split_ifs with hli
    · subst hli
      simp [mul_comm]
    · simp

/-- The skew derivatives of a power of a generator. -/
theorem rightDerivation_pow (q : I → I → kˣ) (i l : I) (n : ℕ) :
    rightDerivation q l (ι k i ^ (n + 1)) =
      if l = i then (∑ m ∈ Finset.range (n + 1), (q i i : k) ^ m) • ι k i ^ n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (ι k i) (n + 1), rightDerivation_mul, ih, rightDerivation_ι, rescale_ι]
    split_ifs with h
    · subst h
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [mul_one, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_succ, pow_zero,
        add_smul, one_smul, Finset.mul_sum, ← pow_succ', add_comm]
    · simp

/-- A multiple of an element lies in the ideal exactly when the factor is zero or the element lies
in the ideal. -/
theorem smul_mem_nicholsIdeal_iff {q : I → I → kˣ} {c : k} {a : FreeAlgebra k I} :
    c • a ∈ nicholsIdeal q ↔ c = 0 ∨ a ∈ nicholsIdeal q := by
  refine ⟨fun h => or_iff_not_imp_left.2 fun hc w => ?_, fun h w => ?_⟩
  · simpa [hc] using h w
  · rcases h with rfl | h
    · simp
    · simp [h w]

/-- A power `x_i ^ n` of a generator vanishes in the Nichols algebra exactly when the `q`-factorial
of `n` at `q i i` is zero. -/
theorem pow_mem_nicholsIdeal_iff {q : I → I → kˣ} {i : I} {n : ℕ} :
    ι k i ^ n ∈ nicholsIdeal q ↔ ∃ m < n, ∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l = 0 := by
  induction n with
  | zero => simpa using fun h => by simpa using mem_nicholsIdeal_iff.1 h
  | succ n ih =>
    have h : ι k i ^ (n + 1) ∈ nicholsIdeal q ↔
        (∑ l ∈ Finset.range (n + 1), (q i i : k) ^ l) • ι k i ^ n ∈ nicholsIdeal q := by
      rw [mem_nicholsIdeal_iff]
      refine ⟨fun h => by simpa [rightDerivation_pow] using h.2 i,
        fun h => ⟨by simp [algebraMapInv], fun l => ?_⟩⟩
      rw [rightDerivation_pow]
      split_ifs
      exacts [h, zero_mem _]
    rw [h, smul_mem_nicholsIdeal_iff, ih]
    refine ⟨fun h => ?_, fun ⟨m, hm, h0⟩ => ?_⟩
    · rcases h with h | ⟨m, hm, h0⟩
      exacts [⟨n, n.lt_succ_self, h⟩, ⟨m, hm.trans n.lt_succ_self, h0⟩]
    · rcases (Nat.lt_succ_iff_lt_or_eq.1 hm) with hm | rfl
      exacts [.inr ⟨m, hm, h0⟩, .inl h0]

/-- The element `(ad_c x_i)^n (x_j)` vanishes in the Nichols algebra exactly when
`q i i ^ m * q i j * q j i = 1` or `1 + q i i + ⋯ + q i i ^ m = 0` for some `m < n`. -/
theorem serreElement_mem_nicholsIdeal_iff {q : I → I → kˣ} {i j : I} (h : i ≠ j) {n : ℕ} :
    serreElement q i j n ∈ nicholsIdeal q ↔ ∃ m < n, q i i ^ m * (q i j * q j i) = 1 ∨
      ∑ l ∈ Finset.range (m + 1), (q i i : k) ^ l = 0 := by
  have h1 : serreElement q i j n ∈ nicholsIdeal q ↔
      (∏ m ∈ Finset.range n, (1 - (q i i : k) ^ m * (q i j * q j i))) • ι k i ^ n ∈
        nicholsIdeal q := by
    rw [mem_nicholsIdeal_iff]
    refine ⟨fun h' => by simpa [rightDerivation_serreElement q h] using h'.2 j,
      fun h' => ⟨algebraMapInv_serreElement q i j n, fun l => ?_⟩⟩
    rw [rightDerivation_serreElement q h]
    split_ifs
    exacts [h', zero_mem _]
  have h2 (m : ℕ) : 1 - (q i i : k) ^ m * (q i j * q j i) = 0 ↔
      q i i ^ m * (q i j * q j i) = 1 := by
    rw [sub_eq_zero, eq_comm, Units.ext_iff]
    simp
  rw [h1, smul_mem_nicholsIdeal_iff, pow_mem_nicholsIdeal_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, h2, and_or_left, exists_or]

end Published3.Links.SerreElement
