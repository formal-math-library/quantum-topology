import Mathlib.FieldTheory.Finite.Basic

/-!
# Generators of the symbols of rational numbers modulo the Kubert relations

The formal combinations of symbols `[q]`, for `q` rational, are taken modulo
`[q + 1] = [q]`, `[-q] = -[q]` and `[n q] = n ∑ [q + j / n]`, where `j` runs over `0, …, n - 1`.
The symbols of the denominators that divide a number `N ≥ 3` are then combinations of the primitive
symbols `[j / N]` with `0 < j < N / 2` prime to `N`.

The proof removes the primes of `N` one at a time. A function on the integers modulo `N` that
respects the relation of the prime `p` is multiplied by `p` under multiplication by `p` on the part
prime to `p`; as `p` has finite order there, the function vanishes.

See more: Kubert, *The universal ordinary distribution*; Milnor, *On polylogarithms, Hurwitz zeta
functions, and the Kubert identities*.

## Main results

* `Hyperbolic.KubertRelations.eq_zero_of_coprime`: a solution of the relations of the primes that
  divide `N` vanishes if it vanishes at the numbers prime to `N`.
* `Hyperbolic.KubertRelations.single_mem_sup_span`: the primitive symbols generate.
-/

open Finset

namespace Hyperbolic.KubertRelations

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {N : ℕ} {F : ℕ → W}

omit [AddCommGroup W] [Module ℚ W] in
/-- A function of period `N` has period `t * N`. -/
theorem apply_add_mul (hF : ∀ a, F (a + N) = F a) (a t : ℕ) : F (a + t * N) = F a := by
  induction t with
  | zero => simp
  | succ t ih => rw [add_mul, one_mul, ← add_assoc, hF, ih]

/-- **One prime of the denominator.** A solution of the relation of the prime `p` that vanishes at
the numbers prime to `p * m` vanishes at those prime to `m`. -/
theorem eq_zero_of_prime {p m : ℕ} (hN : N ≠ 0) (hp : p.Prime) (hpN : p ∣ N) (hpm : ¬ p ∣ m)
    (hm : m ∣ N) (hF : ∀ a, F (a + N) = F a)
    (hd : ∀ a, F (p * a) = (p : ℚ) • ∑ i ∈ range p, F (a + i * (N / p)))
    (h : ∀ a, a.Coprime (p * m) → F a = 0) {a : ℕ} (ha : a.Coprime m) : F a = 0 := by
  obtain ⟨k, M, hM, hNM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hp.ne_one
  have hk : k ≠ 0 := by
    rintro rfl
    exact hM (by simpa [hNM] using hpN)
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := Nat.exists_eq_add_one_of_ne_zero hk
  have hdiv : N / p = p ^ k * M := by
    rw [hNM, pow_succ, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
  have hmM : m ∣ M := by
    rw [hNM] at hm
    exact (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm.pow_right _).dvd_of_dvd_mul_left hm
  -- the numbers divisible by a small power of `p`
  have h₁ : ∀ j ≤ k, ∀ b : ℕ, b.Coprime (p * m) → F (p ^ j * b) = 0 := by
    intro j
    induction j with
    | zero => intro _ b hb; simpa using h b hb
    | succ j ih =>
      intro hj b hb
      rw [pow_succ', mul_assoc, hd, sum_eq_zero, smul_zero]
      intro i _
      obtain ⟨l, rfl⟩ : ∃ l, k = j + 1 + l := ⟨k - (j + 1), by omega⟩
      have e : p ^ j * b + i * (N / p) = p ^ j * (b + i * (p ^ (l + 1) * M)) := by
        rw [hdiv]; ring
      rw [e]
      refine ih (by omega) _ ?_
      obtain ⟨t, ht⟩ : p * m ∣ p ^ (l + 1) * M :=
        mul_dvd_mul (dvd_pow_self p (Nat.succ_ne_zero l)) hmM
      rw [ht, show b + i * (p * m * t) = b + i * t * (p * m) by ring]
      exact (Nat.coprime_add_mul_right_left b (p * m) (i * t)).2 hb
  -- multiplication by `p` on the numbers divisible by the full power of `p`
  have h₂ : ∀ c : ℕ, c.Coprime m → F (p * (p ^ (k + 1) * c)) = (p : ℚ) • F (p ^ (k + 1) * c) := by
    intro c hc
    rw [hd, sum_eq_single_of_mem 0 (mem_range.2 hp.pos), zero_mul, add_zero]
    intro i hi hi₀
    rw [show p ^ (k + 1) * c + i * (N / p) = p ^ k * (p * c + i * M) by rw [hdiv]; ring]
    refine h₁ k le_rfl _ (Nat.Coprime.mul_right ?_ ?_)
    · refine ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hdvd => ?_).symm
      rcases hp.dvd_mul.1 ((Nat.dvd_add_right (dvd_mul_right p c)).1 hdvd) with hi' | hM'
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hi₀) hi') (by simpa using hi)
      · exact hM hM'
    · obtain ⟨t, rfl⟩ := hmM
      rw [show p * c + i * (m * t) = p * c + i * t * m by ring]
      exact (Nat.coprime_add_mul_right_left _ m _).2
        (Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm) hc)
  have h₃ : ∀ (r : ℕ) (c : ℕ), c.Coprime m →
      F (p ^ r * (p ^ (k + 1) * c)) = (p : ℚ) ^ r • F (p ^ (k + 1) * c) := by
    intro r
    induction r with
    | zero => intro c _; simp
    | succ r ih =>
      intro c hc
      rw [show p ^ (r + 1) * (p ^ (k + 1) * c) = p ^ r * (p ^ (k + 1) * (p * c)) by ring,
        ih _ (Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm) hc),
        show p ^ (k + 1) * (p * c) = p * (p ^ (k + 1) * c) by ring, h₂ c hc, smul_smul, ← pow_succ]
  have hM₀ : 0 < M := Nat.pos_of_ne_zero fun h => hM (h ▸ dvd_zero p)
  have h₄ : ∀ c : ℕ, c.Coprime m → F (p ^ (k + 1) * c) = 0 := by
    intro c hc
    have hr : M.totient ≠ 0 := (Nat.totient_pos.2 hM₀).ne'
    obtain ⟨t, ht⟩ : ∃ t, p ^ M.totient = 1 + t * M := by
      have h := Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp).2 hM)
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h.symm
      exact ⟨t, by rw [mul_comm t, ← ht]; have := Nat.one_le_pow M.totient p hp.pos; omega⟩
    have h := h₃ M.totient c hc
    rw [show p ^ M.totient * (p ^ (k + 1) * c) = p ^ (k + 1) * c + t * c * N by rw [ht, hNM]; ring,
      apply_add_mul hF] at h
    have h' : ((p : ℚ) ^ M.totient - 1) • F (p ^ (k + 1) * c) = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    refine (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 ?_)
    exact_mod_cast (Nat.one_lt_pow hr hp.one_lt).ne'
  rcases eq_or_ne a 0 with rfl | ha₀
  · simpa using h₄ 0 ha
  obtain ⟨j, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha₀ p hp.ne_one
  have hbm : b.Coprime m := Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) ha
  rcases le_or_gt j k with hj | hj
  · exact h₁ j hj b (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).2 hb).symm hbm)
  · obtain ⟨l, rfl⟩ : ∃ l, j = k + 1 + l := ⟨j - (k + 1), by omega⟩
    rw [pow_add, mul_assoc]
    exact h₄ _ (Nat.Coprime.mul_left (((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).pow_left _) hbm)

/-- **All primes of the denominator.** A function of period `N` that solves the relations of the
primes that divide `N` vanishes if it vanishes at the numbers prime to `N`. -/
theorem eq_zero_of_coprime (hN : N ≠ 0) (hF : ∀ a, F (a + N) = F a)
    (hd : ∀ p : ℕ, p.Prime → p ∣ N → ∀ a,
      F (p * a) = (p : ℚ) • ∑ i ∈ range p, F (a + i * (N / p)))
    (h : ∀ a, a.Coprime N → F a = 0) (a : ℕ) : F a = 0 := by
  have key : ∀ T ⊆ N.primeFactors, ∀ a : ℕ, a.Coprime (∏ p ∈ N.primeFactors \ T, p) → F a = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ a ha
      refine h a (Nat.coprime_of_dvd fun p hp hpa hpN => ?_)
      rw [sdiff_empty] at ha
      exact hp.one_lt.ne' (Nat.dvd_one.1 (ha ▸ Nat.dvd_gcd hpa
        (dvd_prod_of_mem _ (hp.mem_primeFactors hpN hN))))
    | insert p T hpT ih =>
      intro hT a ha
      have hp := hT (mem_insert_self p T)
      have hp' := Nat.prime_of_mem_primeFactors hp
      refine eq_zero_of_prime hN hp' (Nat.dvd_of_mem_primeFactors hp) ?_ ?_ hF
        (hd p hp' (Nat.dvd_of_mem_primeFactors hp)) (fun b hb => ih ((subset_insert p T).trans hT) b
          ?_) ha
      · rw [Prime.dvd_finsetProd_iff hp'.prime]
        rintro ⟨q, hq, hpq⟩
        rw [mem_sdiff] at hq
        rw [Nat.prime_dvd_prime_iff_eq hp' (Nat.prime_of_mem_primeFactors hq.1)] at hpq
        exact hq.2 (hpq ▸ mem_insert_self p T)
      · exact (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd N)
      · have e : N.primeFactors \ T = insert p (N.primeFactors \ insert p T) := by
          ext q
          simp only [mem_sdiff, mem_insert]
          grind
        rwa [e, prod_insert (by simp)]
  exact key N.primeFactors Subset.rfl a (by simp)

section Generation

open Finsupp Submodule

variable {P : Submodule ℚ (ℚ →₀ ℚ)}

/-- The symbols of two numbers that differ by an integer agree modulo the relations. -/
theorem single_add_intCast_sub_mem (h₁ : ∀ q : ℚ, single (q + 1) 1 - single q 1 ∈ P) (q : ℚ)
    (k : ℤ) : single (q + k) 1 - single q 1 ∈ P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := P.add_mem (h₁ (q + (k : ℤ))) ih
    rwa [sub_add_sub_cancel, add_assoc, ← Int.cast_one, ← Int.cast_add] at this
  | pred k ih =>
    have := P.sub_mem ih (h₁ (q + (-(k : ℤ) - 1 : ℤ)))
    rw [show q + ((-(k : ℤ) - 1 : ℤ) : ℚ) + 1 = q + (-(k : ℤ) : ℤ) by push_cast; ring] at this
    convert this using 1
    abel

/-- **The primitive symbols generate.** Modulo the relations of period one, of oddness and of
multiplication, the symbol of a rational number whose denominator divides `N ≥ 3` is a combination
of the symbols `[j / N]` with `0 < j < N / 2` prime to `N`. -/
theorem single_mem_sup_span (h₁ : ∀ q : ℚ, single (q + 1) 1 - single q 1 ∈ P)
    (h₂ : ∀ q : ℚ, single (-q) 1 + single q 1 ∈ P)
    (h₃ : ∀ (n : ℕ) (q : ℚ), n ≠ 0 →
      single (n * q) 1 - (n : ℚ) • ∑ j ∈ range n, single (q + j / n) 1 ∈ P)
    {N : ℕ} (hN : 3 ≤ N) {q : ℚ} (hq : q.den ∣ N) :
    single q 1 ∈ P ⊔ span ℚ
      {x | ∃ j : ℕ, 0 < j ∧ 2 * j < N ∧ j.Coprime N ∧ x = single ((j : ℚ) / N) 1} := by
  set Q := P ⊔ span ℚ {x : ℚ →₀ ℚ | ∃ j : ℕ, 0 < j ∧ 2 * j < N ∧ j.Coprime N ∧
    x = single ((j : ℚ) / N) 1} with hQ
  have hPQ : P ≤ Q := le_sup_left
  have hN₀ : N ≠ 0 := by omega
  have hN₁ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN₀
  have hsymm : ∀ {x y : ℚ →₀ ℚ}, x - y ∈ P → (x ∈ Q ↔ y ∈ Q) := fun {x y} h =>
    ⟨fun hx => by simpa using Q.sub_mem hx (hPQ h), fun hy => by simpa using Q.add_mem (hPQ h) hy⟩
  -- the symbols of the numbers prime to `N`
  have hprim : ∀ a : ℕ, a.Coprime N → single ((a : ℚ) / N) 1 ∈ Q := by
    intro a ha
    have hmod : single ((a : ℚ) / N) 1 - single (((a % N : ℕ) : ℚ) / N) 1 ∈ P := by
      have := single_add_intCast_sub_mem h₁ (((a % N : ℕ) : ℚ) / N) (a / N : ℕ)
      rwa [show ((a % N : ℕ) : ℚ) / N + ((a / N : ℕ) : ℤ) = a / N by
        rw [Int.cast_natCast, div_add' _ _ _ hN₁]
        congr 1
        exact_mod_cast Nat.mod_add_div' a N] at this
    rw [hsymm hmod]
    have hb : (a % N).Coprime N := by
      rwa [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero hN₀)
    generalize a % N = b at hb hlt
    have hb₀ : b ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hb
      omega
    rcases lt_trichotomy (2 * b) N with hbN | hbN | hbN
    · exact mem_sup_right (subset_span ⟨b, Nat.pos_of_ne_zero hb₀, hbN, hb, rfl⟩)
    · have := Nat.Coprime.eq_one_of_dvd hb ⟨2, by omega⟩
      omega
    · have hc : single (((N - b : ℕ) : ℚ) / N) 1 ∈ Q :=
        mem_sup_right (subset_span ⟨N - b, by omega, by omega,
          (Nat.coprime_self_sub_left hlt.le).2 hb, rfl⟩)
      rw [Nat.cast_sub hlt.le, sub_div, div_self hN₁, sub_eq_neg_add, hsymm (h₁ _)] at hc
      simpa using Q.sub_mem (hPQ (h₂ ((b : ℚ) / N))) hc
  -- all symbols of denominator `N`
  have hall : ∀ a : ℕ, Q.mkQ (single ((a : ℚ) / N) 1) = 0 := by
    refine eq_zero_of_coprime hN₀ (fun a => ?_) (fun p hp hpN a => ?_) fun a ha => by
      simpa using hprim a ha
    · rw [← sub_eq_zero, ← map_sub, Nat.cast_add, add_div, div_self hN₁, mkQ_apply,
        Quotient.mk_eq_zero]
      exact hPQ (h₁ _)
    · rw [← sub_eq_zero, ← map_sum, ← map_smul, ← map_sub]
      have := hPQ (h₃ p ((a : ℚ) / N) hp.ne_zero)
      simp only [mkQ_apply, Quotient.mk_eq_zero]
      convert this using 5 with i hi
      · push_cast; ring
      · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_div hpN (Nat.cast_ne_zero.2 hp.ne_zero)]
        have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
        field_simp
  obtain ⟨d, hd⟩ := hq
  have hqN : q = (q.num * d : ℤ) / N := by
    have hd₀ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hN₀ (by rw [hd, h, mul_zero])
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hd]
    push_cast
    rw [mul_div_mul_right _ _ hd₀]
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le
    (Int.emod_nonneg (q.num * d) (Int.natCast_ne_zero.2 hN₀))
  have hq' : q = (a : ℚ) / N + ((q.num * d / N : ℤ) : ℚ) := by
    conv_lhs => rw [hqN]
    rw [div_add' _ _ _ hN₁]
    congr 1
    have := Int.emod_add_mul_ediv (q.num * d) N
    rw [ha] at this
    rw [mul_comm (N : ℤ)] at this
    exact_mod_cast this.symm
  rw [hq', hsymm (single_add_intCast_sub_mem h₁ _ _)]
  simpa using hall a

end Generation

end Hyperbolic.KubertRelations
