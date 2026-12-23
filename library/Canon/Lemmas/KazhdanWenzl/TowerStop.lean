import Canon.Lemmas.KazhdanWenzl.TowerRecursion
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Towers in which both chains stop

In the reconstruction of a tensor category with the fusion rules of `SL_n` at level `K` the
chain of the antisymmetric idempotents of the tower (`KazhdanWenzl.Tower.Chain`) stops at the
level `n`, and the chain of the symmetric idempotents, a chain of the complementary tower, stops
at the level `K`. This file computes what that forces. Let `q` be a scalar with
`τ (1 + q) ^ 2 = q` and write `[j] = 1 + q + ⋯ + q ^ (j - 1)`.

* `KazhdanWenzl.Tower.Chain.s_mul_geom_sum_of_lt`: on a chain of length `N` the scalars are
  `s j = q [j] / ((1 + q) [j + 1])` for `j < N`, and `[j + 1]`, `[j + 2]` are not zero.
* `KazhdanWenzl.Tower.Chain.eta_mul_geom_sum`: if a chain stops after the level `N + 1`, then
  `η (1 + q) [N + 1] = d q [N]`.
* `KazhdanWenzl.Tower.Chain.geom_sum_eq_zero_of_stop`: if a chain stops after the level `n` and
  a chain of the complementary tower stops after the level `K`, then `[n + K] = 0`.
* `KazhdanWenzl.Tower.Chain.isPrimitiveRoot_of_stop`: then `q` is a primitive root of unity of
  order `n + K`, if `n + K` is not zero in the field.
-/

namespace KazhdanWenzl

universe u v

namespace Tower.Chain

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]
  {T : Tower F A} {N : ℕ}

/-- On a chain of length `N`, for `q` with `τ * (1 + q) ^ 2 = q` and `j < N`: the scalars are
`s j = q [j] / ((1 + q) [j + 1])`, and `[j + 1]` and `[j + 2]` are not zero, where
`[k] = 1 + q + ⋯ + q ^ (k - 1)`. -/
theorem s_mul_geom_sum_of_lt (c : T.Chain N) (hηd : T.η ≠ T.d) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) {j : ℕ} (hj : j < N) :
    (∑ i ∈ Finset.range (j + 1), q ^ i) ≠ 0 ∧ (∑ i ∈ Finset.range (j + 1 + 1), q ^ i) ≠ 0 ∧
      c.s j * ((1 + q) * ∑ i ∈ Finset.range (j + 1), q ^ i) =
        q * ∑ i ∈ Finset.range j, q ^ i := by
  have hq1 : (1 + q) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, mul_zero] at hq
    rw [← hq, add_zero] at h
    exact one_ne_zero h
  induction j with
  | zero =>
    refine ⟨by simp, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      exact hq1
    · rw [c.s_zero hj]
      simp
  | succ j ih =>
    obtain ⟨hu, hu', hs⟩ := ih (Nat.lt_of_succ_lt hj)
    have hrec := c.recursion hηd hj
    have hs1 : c.s (j + 1) ≠ 1 := c.s_ne_one hηd hj
    have hb : ∑ i ∈ Finset.range (j + 1), q ^ i = q * ∑ i ∈ Finset.range j, q ^ i + 1 :=
      geom_sum_succ
    have hcc : ∑ i ∈ Finset.range (j + 1 + 1), q ^ i =
        q * ∑ i ∈ Finset.range (j + 1), q ^ i + 1 := geom_sum_succ
    have hdd : ∑ i ∈ Finset.range (j + 1 + 1 + 1), q ^ i =
        q * ∑ i ∈ Finset.range (j + 1 + 1), q ^ i + 1 := geom_sum_succ
    generalize c.s j = s at hs hrec
    generalize c.s (j + 1) = s' at hrec hs1 ⊢
    generalize ∑ i ∈ Finset.range j, q ^ i = a at hs hb
    generalize ∑ i ∈ Finset.range (j + 1), q ^ i = b at hu hs hb hcc ⊢
    generalize ∑ i ∈ Finset.range (j + 1 + 1), q ^ i = c' at hu' hcc hdd ⊢
    generalize ∑ i ∈ Finset.range (j + 1 + 1 + 1), q ^ i = d' at hdd ⊢
    -- `(1 - s) (1 + q) [j + 1] = [j + 2]`
    have h1 : (1 - s) * ((1 + q) * b) = c' := by
      linear_combination (-1 : F) * hs - hcc + hb
    have h2 : s' * ((1 + q) * c') = q * b := by
      linear_combination (-s' * (1 + q)) * h1 + ((1 + q) ^ 2 * b) * hrec + b * hq
    -- `(1 - s') (1 + q) [j + 2] = [j + 3]`
    have h3 : (1 - s') * ((1 + q) * c') = d' := by
      linear_combination (-1 : F) * h2 - hdd + hcc
    refine ⟨hu', ?_, h2⟩
    rw [← h3]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hs1)) (mul_ne_zero hq1 hu')

/-- If a chain stops after the level `N + 1` and `τ * (1 + q) ^ 2 = q`, then
`η (1 + q) [N + 1] = d q [N]`: the partial trace of the idempotent is determined by `q`, by
the length of the chain and by the partial trace of `1`. -/
theorem eta_mul_geom_sum (c : T.Chain (N + 1)) (hz : c.z (N + 1 + 1) = 0) (hηd : T.η ≠ T.d)
    (q : F) (hq : T.τ * (1 + q) ^ 2 = q) :
    T.η * ((1 + q) * ∑ i ∈ Finset.range (N + 1), q ^ i) =
      T.d * (q * ∑ i ∈ Finset.range N, q ^ i) := by
  obtain ⟨-, -, hs⟩ := c.s_mul_geom_sum_of_lt hηd q hq (Nat.lt_succ_self N)
  rw [c.eta_eq hz]
  linear_combination T.d * hs

/-- **Two stopping chains.** If a chain of a tower stops after the level `N + 1` and a chain
of the complementary tower stops after the level `M + 1`, and `τ * (1 + q) ^ 2 = q`, then
`1 + q + ⋯ + q ^ (N + M + 1) = 0`. -/
theorem geom_sum_eq_zero_of_stop {M : ℕ} (c : T.Chain (N + 1)) (c' : T.compl.Chain (M + 1))
    (hz : c.z (N + 1 + 1) = 0) (hz' : c'.z (M + 1 + 1) = 0) (hη : T.η ≠ 0) (hηd : T.η ≠ T.d)
    (hd : T.d ≠ 0) (q : F) (hq : T.τ * (1 + q) ^ 2 = q) :
    ∑ i ∈ Finset.range (N + 1 + (M + 1)), q ^ i = 0 := by
  have hηd' : T.compl.η ≠ T.compl.d := fun h0 => hη (sub_eq_self.1 h0)
  have e1 := c.eta_mul_geom_sum hz hηd q hq
  have e2 := c'.eta_mul_geom_sum hz' hηd' q hq
  rw [compl_η, compl_d] at e2
  have ha : ∑ i ∈ Finset.range (N + 1), q ^ i = q * ∑ i ∈ Finset.range N, q ^ i + 1 :=
    geom_sum_succ
  have hb : ∑ i ∈ Finset.range (M + 1), q ^ i = q * ∑ i ∈ Finset.range M, q ^ i + 1 :=
    geom_sum_succ
  have hpow : (∑ i ∈ Finset.range (N + 1), q ^ i) * (q - 1) = q ^ (N + 1) - 1 := geom_sum_mul _ _
  have hsplit : ∑ i ∈ Finset.range (N + 1 + (M + 1)), q ^ i =
      ∑ i ∈ Finset.range (N + 1), q ^ i + q ^ (N + 1) * ∑ i ∈ Finset.range (M + 1), q ^ i := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    simp only [pow_add]
  rw [hsplit]
  generalize ∑ i ∈ Finset.range N, q ^ i = a0 at e1 ha
  generalize ∑ i ∈ Finset.range M, q ^ i = b0 at e2 hb
  generalize ∑ i ∈ Finset.range (N + 1), q ^ i = a at e1 ha hpow ⊢
  generalize ∑ i ∈ Finset.range (M + 1), q ^ i = b at e2 hb ⊢
  generalize q ^ (N + 1) = p at hpow ⊢
  have key : T.d * (a + p * b) = 0 := by
    linear_combination b * e1 + a * e2 + (-T.d * b) * ha + (-T.d * a) * hb + (-T.d * b) * hpow
  exact (mul_eq_zero.1 key).resolve_left hd

/-- **The parameter of a tower in which both chains stop is a primitive root of unity.** If a
chain of a tower stops after the level `N + 1`, a chain of the complementary tower stops after
the level `M + 1`, and `N + M + 2` is not zero in the field, then every `q` with
`τ * (1 + q) ^ 2 = q` is a primitive root of unity of order `N + M + 2`. -/
theorem isPrimitiveRoot_of_stop {M : ℕ} (c : T.Chain (N + 1)) (c' : T.compl.Chain (M + 1))
    (hz : c.z (N + 1 + 1) = 0) (hz' : c'.z (M + 1 + 1) = 0) (hη : T.η ≠ 0) (hηd : T.η ≠ T.d)
    (hd : T.d ≠ 0) (hchar : ((N + 1 + (M + 1) : ℕ) : F) ≠ 0) (q : F)
    (hq : T.τ * (1 + q) ^ 2 = q) : IsPrimitiveRoot q (N + 1 + (M + 1)) := by
  have hηd' : T.compl.η ≠ T.compl.d := fun h0 => hη (sub_eq_self.1 h0)
  have hsum := geom_sum_eq_zero_of_stop c c' hz hz' hη hηd hd q hq
  have hq1 : q ≠ 1 := by
    rintro rfl
    apply hchar
    rw [← hsum]
    simp
  have hzero : ∀ j : ℕ, q ^ j = 1 → ∑ i ∈ Finset.range j, q ^ i = 0 := fun j hj => by
    have h := geom_sum_mul q j
    rw [hj, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hq1)
  have hpow : q ^ (N + 1 + (M + 1)) = 1 := by
    have h := geom_sum_mul q (N + 1 + (M + 1))
    rw [hsum, zero_mul] at h
    exact (sub_eq_zero.1 h.symm)
  -- the quantum integers that do not vanish
  have hN : ∀ j : ℕ, 1 ≤ j → j ≤ N + 2 → ∑ i ∈ Finset.range j, q ^ i ≠ 0 := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (N + 2) with h | h
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact (c.s_mul_geom_sum_of_lt hηd q hq (by omega : j < N + 1)).1
    · obtain rfl : j = N + 1 + 1 := by omega
      exact (c.s_mul_geom_sum_of_lt hηd q hq (Nat.lt_succ_self N)).2.1
  have hM : ∀ j : ℕ, 1 ≤ j → j ≤ M + 2 → ∑ i ∈ Finset.range j, q ^ i ≠ 0 := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (M + 2) with h | h
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact (c'.s_mul_geom_sum_of_lt hηd' q hq (by omega : j < M + 1)).1
    · obtain rfl : j = M + 1 + 1 := by omega
      exact (c'.s_mul_geom_sum_of_lt hηd' q hq (Nat.lt_succ_self M)).2.1
  refine IsPrimitiveRoot.mk_of_lt q (by omega) hpow fun l hl0 hl hql => ?_
  -- the order of `q` divides `l` and `N + M + 2`, and is larger than `N + 2` and `M + 2`
  have ho := orderOf_dvd_of_pow_eq_one hql
  have ho' := orderOf_dvd_of_pow_eq_one hpow
  have ho0 : 0 < orderOf q := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at ho
    omega
  have hsum0 := hzero (orderOf q) (pow_orderOf_eq_one q)
  have h1 : N + 2 < orderOf q := by
    by_contra hle
    exact hN (orderOf q) ho0 (by omega) hsum0
  have h2 : M + 2 < orderOf q := by
    by_contra hle
    exact hM (orderOf q) ho0 (by omega) hsum0
  obtain ⟨a, ha⟩ := ho'
  have hle := Nat.le_of_dvd hl0 ho
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · omega
  have : orderOf q * 2 ≤ orderOf q * a := Nat.mul_le_mul_left _ ha2
  omega

end Tower.Chain

end KazhdanWenzl
