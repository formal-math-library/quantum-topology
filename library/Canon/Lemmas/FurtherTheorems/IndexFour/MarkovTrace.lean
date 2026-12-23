import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.Extremal

/-!
# Traces on a λ-lattice satisfy the Markov condition

A trace on the union of a λ-lattice that is dominated by the trace of the lattice multiplies the
values on `A 0 j` by `λ` when a Jones projection beyond `A 0 j` is added: the elements
`x * (e n - λ)`, for far and spread `n`, have one value and are orthogonal. So the trace is known on
the ideal of `e (k + 1)` as soon as it is known on `A 0 k`, and it is extremal if `A 0 (k + 2)` is
always the sum of this ideal and the scalars.

## Main results

* `FurtherTheorems.IndexFour.apply_mul_e`: the Markov condition.
* `FurtherTheorems.IndexFour.isExtremalOn_core_zero`: extremality of the trace.
-/

open LambdaLattice

namespace FurtherTheorems.IndexFour

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {S : StarSubalgebra ℂ 𝔄} {φ : S →ₗ[ℂ] ℂ}

/-- A functional dominated by the trace that has one value at infinitely many orthogonal elements of
one length vanishes at them. -/
theorem eq_zero_of_forall_apply_eq
    (hd : ∀ x : S, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x : 𝔄)).re, φ (star x * x) = r)
    {w : ℕ → S} {c : ℂ} (hc : ∀ i, φ (w i) = c) {C : ℝ}
    (hC : ∀ i, L.tr (star (w i : 𝔄) * w i) = C)
    (horth : ∀ i j, i ≠ j → L.tr (star (w i : 𝔄) * w j) = 0) : c = 0 := by
  have hpos : ∀ x : S, ∃ r : ℝ, 0 ≤ r ∧ φ (star x * x) = r := fun x => by
    obtain ⟨r, hr, hx⟩ := hd x
    exact ⟨r, hr.1, hx⟩
  have h1 : 0 ≤ (φ 1).re := by
    obtain ⟨r, hr, h⟩ := hpos 1
    rw [star_one, one_mul] at h
    rwa [h, Complex.ofReal_re]
  have hsum : ∀ N : ℕ, (N : ℝ) ^ 2 * Complex.normSq c ≤ (φ 1).re * (N * C) := fun N => by
    have h2 : φ (∑ i ∈ Finset.range N, w i) = N * c := by
      rw [map_sum, Finset.sum_congr rfl fun i _ => hc i, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have h3 : L.tr (star ((∑ i ∈ Finset.range N, w i : S) : 𝔄) *
        ((∑ i ∈ Finset.range N, w i : S) : 𝔄)) = ((N * C : ℝ) : ℂ) := by
      rw [AddSubmonoidClass.coe_finsetSum, star_sum, Finset.sum_mul_sum, map_sum,
        Finset.sum_congr rfl fun i hi => (map_sum L.tr _ _).trans (Finset.sum_eq_single i
          (fun j _ hji => horth i j hji.symm) fun h => absurd hi h),
        Finset.sum_congr rfl fun i _ => hC i, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    have h4 := normSq_apply_le φ hpos (∑ i ∈ Finset.range N, w i)
    obtain ⟨r, hr, hrz⟩ := hd (∑ i ∈ Finset.range N, w i)
    rw [h2, hrz, Complex.ofReal_re, Complex.normSq_mul, Complex.normSq_natCast, ← sq] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ h1)
    have h5 : r ≤ (L.tr (star ((∑ i ∈ Finset.range N, w i : S) : 𝔄) *
        ((∑ i ∈ Finset.range N, w i : S) : 𝔄))).re := hr.2
    rwa [h3, Complex.ofReal_re] at h5
  by_contra hne
  have hB : 0 < Complex.normSq c := Complex.normSq_pos.2 hne
  obtain ⟨N, hN⟩ := exists_nat_gt ((φ 1).re * C / Complex.normSq c)
  have h6 := hsum (N + 1)
  rw [div_lt_iff₀ hB] at hN
  push_cast at h6
  nlinarith

section Core

variable {φ : L.core 0 →ₗ[ℂ] ℂ}

/-- The union of the algebras `A 0 j` is everything. -/
theorem mem_core_zero (L : LambdaLattice 𝔄) (x : 𝔄) : x ∈ L.core 0 := by
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  exact (le_iSup (fun j => L.alg 0 j) n : L.alg 0 n ≤ L.core 0) hn

/-- A trace does not distinguish the Jones projections beyond `A 0 j`. -/
theorem apply_mul_e_eq (hφ : ∀ x y : L.core 0, φ (x * y) = φ (y * x)) {j n : ℕ} (hn : j + 1 ≤ n)
    {x : 𝔄} (hx : x ∈ L.alg 0 j) :
    φ ⟨x * L.e n, mem_core_zero L _⟩ = φ ⟨x * L.e (j + 1), mem_core_zero L _⟩ := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih]
    have hne : (L.modulus : ℂ)⁻¹ ^ 2 ≠ 0 := L.inv_modulus_sq_ne_zero
    let X : L.core 0 := ⟨x, mem_core_zero L _⟩
    let E : ℕ → L.core 0 := fun k => ⟨L.e k, mem_core_zero L _⟩
    have hcomm : ∀ k, n ≤ k → E k * X = X * E k := fun k hk =>
      Subtype.ext (L.e_mul_comm_of_mem (by omega) hx)
    have hsq : ∀ k, 1 ≤ k → E k * E k = E k := fun k hk =>
      Subtype.ext (L.e_isStarProjection k hk).isIdempotentElem.eq
    have h1 : E n * E (n + 1) * E n = ((L.modulus : ℂ)⁻¹ ^ 2) • E n :=
      Subtype.ext (L.e_mul_e_succ_mul_e n (by omega))
    have h2 : E (n + 1) * E n * E (n + 1) = ((L.modulus : ℂ)⁻¹ ^ 2) • E (n + 1) :=
      Subtype.ext (L.e_succ_mul_e_mul_e_succ n (by omega))
    have h3 : ∀ k, φ (X * (((L.modulus : ℂ)⁻¹ ^ 2) • E k)) =
        (L.modulus : ℂ)⁻¹ ^ 2 * φ (X * E k) := fun k => by
      rw [mul_smul_comm, map_smul, smul_eq_mul]
    have key : φ (X * E (n + 1)) = φ (X * E n) := by
      refine mul_left_cancel₀ hne ?_
      rw [← h3, ← h3, ← h1, ← h2]
      calc φ (X * (E (n + 1) * E n * E (n + 1)))
          = φ (E (n + 1) * (X * (E (n + 1) * E n))) := by rw [← mul_assoc X, hφ]
        _ = φ (X * (E (n + 1) * E n)) := by
          rw [← mul_assoc, hcomm _ (by omega), mul_assoc, ← mul_assoc (E (n + 1)), hsq _ (by omega)]
        _ = φ (E n * (X * E (n + 1))) := by rw [← mul_assoc, hφ]
        _ = φ (X * (E n * E (n + 1))) := by rw [← mul_assoc, hcomm _ le_rfl, mul_assoc]
        _ = φ (E n * (X * (E n * E (n + 1)))) := by
          rw [← mul_assoc (E n), hcomm _ le_rfl, mul_assoc, ← mul_assoc (E n), hsq _ (by omega)]
        _ = φ (X * (E n * E (n + 1) * E n)) := by rw [hφ, mul_assoc]
    exact key

/-- **The Markov condition**: a trace dominated by the trace of the λ-lattice multiplies its values
on `A 0 j` by `λ` when a Jones projection beyond `A 0 j` is added. -/
theorem apply_mul_e (hφ : ∀ x y : L.core 0, φ (x * y) = φ (y * x))
    (hd : ∀ x : L.core 0, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x : 𝔄)).re, φ (star x * x) = r)
    {j n : ℕ} (hn : j + 1 ≤ n) {x : 𝔄} (hx : x ∈ L.alg 0 j) :
    φ ⟨x * L.e n, mem_core_zero L _⟩ = (L.modulus : ℂ)⁻¹ ^ 2 * φ ⟨x, mem_core_zero L _⟩ := by
  rw [apply_mul_e_eq hφ hn hx, ← sub_eq_zero]
  set l : ℂ := (L.modulus : ℂ)⁻¹ ^ 2
  have hl : l = ((L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := L.inv_modulus_sq_eq_ofReal
  let w : ℕ → L.core 0 := fun i => ⟨x * L.e (j + 1 + 2 * i) - l • x, mem_core_zero L _⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, L.tr (star x * x) = C := by
    by_cases h0 : x = 0
    · exact ⟨0, by rw [h0, mul_zero, map_zero, Complex.ofReal_zero]⟩
    · obtain ⟨r, -, hr⟩ := L.tr_star_mul_self_pos x h0
      exact ⟨r, hr⟩
  have hcomm : ∀ i, L.e (j + 1 + 2 * i) * x = x * L.e (j + 1 + 2 * i) := fun i =>
    L.e_mul_comm_of_mem (by omega) hx
  have hself : ∀ i, star (L.e (j + 1 + 2 * i)) = L.e (j + 1 + 2 * i) := fun i =>
    (L.e_isStarProjection _ (by omega)).isSelfAdjoint.star_eq
  have hstar : ∀ i, star (w i : 𝔄) = star x * L.e (j + 1 + 2 * i) - l • star x := fun i => by
    change star (x * L.e (j + 1 + 2 * i) - l • x) = _
    rw [← hcomm, star_sub, star_mul, star_smul, hself, hl, Complex.star_def, Complex.conj_ofReal]
  have hxx : star x * x ∈ L.alg 0 j := mul_mem (star_mem hx) hx
  have hmem : ∀ {a b : ℕ}, a ≤ b → L.alg 0 a ≤ L.alg 0 b := fun h => L.alg_mono _ _ _ _ le_rfl h
  have hy : ∀ i, L.tr (star x * x * L.e (j + 1 + 2 * i)) = l * C := fun i => by
    rw [L.tr_mul_e (by omega) (hmem (by omega) hxx), hC]
  have hprod : ∀ i k, L.tr (star (w i : 𝔄) * w k) =
      L.tr (star x * x * L.e (j + 1 + 2 * i) * L.e (j + 1 + 2 * k)) - l ^ 2 * C := fun i k => by
    have e : star (w i : 𝔄) * w k = star x * x * L.e (j + 1 + 2 * i) * L.e (j + 1 + 2 * k) -
        l • (star x * x * L.e (j + 1 + 2 * i)) - l • (star x * x * L.e (j + 1 + 2 * k)) +
          l • l • (star x * x) := by
      rw [hstar]
      change (_ - _) * (x * L.e (j + 1 + 2 * k) - l • x) = _
      rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        ← mul_assoc, mul_assoc (star x) (L.e _) x, hcomm, ← mul_assoc, ← mul_assoc]
      abel
    rw [e, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, map_smul, hy, hy, hC]
    simp only [smul_eq_mul]
    ring
  have hlt : ∀ i k, i < k →
      L.tr (star x * x * L.e (j + 1 + 2 * i) * L.e (j + 1 + 2 * k)) = l ^ 2 * C := fun i k h => by
    rw [L.tr_mul_e (by omega) (mul_mem (hmem (by omega) hxx)
      (L.alg_mono _ _ _ _ (Nat.zero_le _) (by omega) (L.e_mem _ (by omega)))), hy]
    change l * (l * C) = _
    ring
  refine eq_zero_of_forall_apply_eq (w := w) (C := (L.modulus⁻¹ ^ 2 - (L.modulus⁻¹ ^ 2) ^ 2) * C)
    hd (fun i => ?_) (fun i => ?_) fun i k hik => ?_
  · change φ (⟨x * L.e (j + 1 + 2 * i), mem_core_zero L _⟩ - l • ⟨x, mem_core_zero L _⟩) = _
    rw [map_sub, map_smul, smul_eq_mul, apply_mul_e_eq hφ (by omega) hx]
  · rw [hprod, mul_assoc (star x * x), (L.e_isStarProjection _ (by omega)).isIdempotentElem.eq, hy,
      hl]
    push_cast
    ring
  · rw [hprod]
    rcases hik.lt_or_gt with h | h
    · rw [hlt i k h, sub_self]
    · rw [mul_assoc, ← L.e_mul_comm _ _ (by omega) (by omega), ← mul_assoc, hlt k i h, sub_self]

/-- A trace dominated by the trace of the λ-lattice is a multiple of it on the ideal of `e (k + 1)`
as soon as it is a multiple of it on `A 0 k`. -/
theorem apply_eq_of_mem_basicIdeal (hφ : ∀ x y : L.core 0, φ (x * y) = φ (y * x))
    (hd : ∀ x : L.core 0, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x : 𝔄)).re, φ (star x * x) = r)
    {k : ℕ} {c : ℂ} (hk : ∀ x ∈ L.alg 0 k, φ ⟨x, mem_core_zero L _⟩ = c * L.tr x) {y : 𝔄}
    (hy : y ∈ L.basicIdeal (k + 2)) : φ ⟨y, mem_core_zero L _⟩ = c * L.tr y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    have hE := (L.e_isStarProjection (k + 1) (by omega)).isIdempotentElem.eq
    obtain ⟨z, hz, hze⟩ := L.exists_mem_mul_e_eq (by omega) (mul_mem hb ha)
    have h1 := hφ ⟨a * L.e (k + 1), mem_core_zero L _⟩ ⟨b, mem_core_zero L _⟩
    have h2 := hφ ⟨L.e (k + 1), mem_core_zero L _⟩ ⟨z * L.e (k + 1), mem_core_zero L _⟩
    have h3 := apply_mul_e hφ hd le_rfl (L.cond_mem 0 k z)
    have h4 := L.e_mul_mul_e 0 (k + 1) (by omega) z hz
    simp only [MulMemClass.mk_mul_mk, ← mul_assoc, h4, Nat.add_sub_cancel] at h1 h2
    simp only [mul_assoc z, hE] at h2
    have h5 : L.tr (a * L.e (k + 1) * b) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr z := by
      rw [L.tr_mul_comm, ← mul_assoc, ← hze, L.tr_mul_e (by omega) hz]
    simp only [Nat.add_succ_sub_one, h1, ← hze, ← h2, h3, hk _ (L.cond_mem 0 k z), L.tr_cond, h5]
    ring
  | zero =>
    have : (⟨0, mem_core_zero L _⟩ : L.core 0) = 0 := rfl
    rw [this, map_zero, map_zero, mul_zero]
  | add y z _ _ hy hz =>
    have : (⟨y + z, mem_core_zero L _⟩ : L.core 0) =
      ⟨y, mem_core_zero L _⟩ + ⟨z, mem_core_zero L _⟩ := rfl
    rw [this, map_add, hy, hz, map_add, mul_add]
  | smul r y _ hy =>
    have : (⟨r • y, mem_core_zero L _⟩ : L.core 0) = r • ⟨y, mem_core_zero L _⟩ := rfl
    rw [this, map_smul, hy, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- **Extremality of the trace**: if `A 0 n` is the scalars and `A 0 (k + 2)` is the sum of the
scalars and of the ideal of `e (k + 1)` for `k ≥ n`, every trace dominated by the trace of the
λ-lattice is a multiple of it. -/
theorem isExtremalOn_core_zero {n : ℕ} (hn : L.alg 0 n = ⊥)
    (h : ∀ k, n ≤ k → ∀ y ∈ L.alg 0 (k + 2), ∃ c : ℂ, y - c • 1 ∈ L.basicIdeal (k + 2)) :
    L.IsExtremalOn (L.core 0) := by
  intro φ hφ hd
  have hone : ∀ r : ℂ, φ ⟨r • 1, mem_core_zero L _⟩ = φ 1 * L.tr (r • 1) := fun r => by
    have : (⟨r • 1, mem_core_zero L _⟩ : L.core 0) = r • 1 := rfl
    rw [this, map_smul, map_smul, L.tr_one, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
  have key : ∀ i, ∀ x ∈ L.alg 0 (n + 2 * i), φ ⟨x, mem_core_zero L _⟩ = φ 1 * L.tr x := fun i => by
    induction i with
    | zero =>
      intro x hx
      rw [mul_zero, add_zero, hn, StarSubalgebra.mem_bot] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [Algebra.algebraMap_eq_smul_one] at *
      exact hone r
    | succ i ih =>
      intro x hx
      obtain ⟨r, hr⟩ := h (n + 2 * i) (by omega) x hx
      have h1 := apply_eq_of_mem_basicIdeal hφ hd ih hr
      have : (⟨x, mem_core_zero L _⟩ : L.core 0) =
        ⟨x - r • 1, mem_core_zero L _⟩ + ⟨r • 1, mem_core_zero L _⟩ :=
          Subtype.ext (sub_add_cancel x (r • 1)).symm
      rw [this, map_add, h1, hone, ← mul_add, ← map_add, sub_add_cancel]
  refine ⟨φ 1, fun x => ?_⟩
  obtain ⟨m, hm⟩ := L.exists_mem_alg (x : 𝔄)
  exact key m x (L.alg_mono _ _ _ _ le_rfl (by omega) hm)

end Core

end FurtherTheorems.IndexFour
