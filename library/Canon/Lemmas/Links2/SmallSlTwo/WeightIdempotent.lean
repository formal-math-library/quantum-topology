/-
The weight idempotents of the small quantum group span the powers of `K`.
-/
import Canon.Published2.SmallSlTwo.WeightIdempotent
import Canon.QuantumGroup.SmallSlTwo

/-!
# The weight idempotents of `u_ζ(sl₂)`

The elements `π_j` are the orthogonal projections onto the eigenspaces of `K`, and the powers of `K`
are combinations of them.
-/

noncomputable section

namespace Published2.SmallSlTwo

open QuantumGroup QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ)
  [hodd : Fact (Odd ℓ)] [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

omit hodd in
/-- A power of `ζ` with an exponent divisible by `ℓ` is `1`. -/
theorem zpow_eq_one {n : ℤ} (h : (ℓ : ℤ) ∣ n) : (ζ : k) ^ n = 1 :=
  (hζ.out.zpow_eq_one_iff_dvd n).2 h

/-- The orthogonality relation for the powers of `ζ²`. -/
theorem sum_zpow (m : ℤ) :
    ∑ j ∈ Finset.range ℓ, (ζ : k) ^ (2 * m * j : ℤ) = if (ℓ : ℤ) ∣ m then (ℓ : k) else 0 := by
  have e : ∀ j : ℕ, (ζ : k) ^ (2 * m * j : ℤ) = ((ζ : k) ^ (2 * m : ℤ)) ^ j := fun j => by
    rw [zpow_mul, zpow_natCast]
  simp only [e]
  split_ifs with h
  · rw [zpow_eq_one ζ ℓ (h.mul_left 2)]
    simp
  · have h1 : (ζ : k) ^ (2 * m : ℤ) ≠ 1 := fun h1 => h (by
      have h2 : (ℓ : ℤ) ∣ 2 * m := (hζ.out.zpow_eq_one_iff_dvd _).1 h1
      refine IsCoprime.dvd_of_dvd_mul_left ?_ h2
      exact_mod_cast Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_right.2 hodd.out))
    have h2 := mul_geom_sum ((ζ : k) ^ (2 * m : ℤ)) ℓ
    rw [← zpow_natCast, ← zpow_mul, zpow_eq_one ζ ℓ (Dvd.intro_left _ rfl), sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h1)

include ζ hζ in
/-- The number `ℓ` is not zero in `k`. -/
theorem natCast_ne_zero : (ℓ : k) ≠ 0 := by
  have : NeZero ℓ := ⟨hodd.out.pos.ne'⟩
  have := hζ.out.neZero'
  exact NeZero.ne _

/-- **Fourier inversion**: the powers of `K` are combinations of the weight idempotents. -/
theorem K_pow_eq_sum (n : ℕ) :
    K ζ ℓ ^ n = ∑ j ∈ Finset.range ℓ, (ζ : k) ^ (-(2 * n * j) : ℤ) • weightIdempotent ζ ℓ j := by
  obtain ⟨m, hm, hnm⟩ : ∃ m ∈ Finset.Icc 1 ℓ, (ℓ : ℤ) ∣ m - n := by
    have hpos := hodd.out.pos
    by_cases h : n % ℓ = 0
    · refine ⟨ℓ, Finset.mem_Icc.2 ⟨hpos, le_rfl⟩, ?_⟩
      exact dvd_sub_self_left.2 (by exact_mod_cast Nat.dvd_of_mod_eq_zero h)
    · refine ⟨n % ℓ, Finset.mem_Icc.2 ⟨Nat.pos_of_ne_zero h, (Nat.mod_lt _ hpos).le⟩, ?_⟩
      push_cast
      exact Int.ModEq.dvd (Int.mod_modEq (n : ℤ) ℓ).symm
  have hK : K ζ ℓ ^ n = K ζ ℓ ^ m := by
    have h1 : n ≡ m [MOD ℓ] := (Nat.modEq_iff_dvd).2 hnm
    rw [pow_eq_pow_mod n (K_pow ζ ℓ), pow_eq_pow_mod m (K_pow ζ ℓ), h1]
  have key : ∀ i ∈ Finset.Icc 1 ℓ, (∑ j ∈ Finset.range ℓ,
      (ζ : k) ^ (-(2 * n * j) : ℤ) * (ζ : k) ^ (2 * i * j : ℤ)) = if i = m then (ℓ : k) else 0 := by
    intro i hi
    have e : ∀ j : ℕ, (ζ : k) ^ (-(2 * n * j) : ℤ) * (ζ : k) ^ (2 * i * j : ℤ) =
        (ζ : k) ^ (2 * (i - n) * j : ℤ) := fun j => by
      rw [← zpow_add₀ ζ.ne_zero]
      congr 1
      ring
    simp only [e]
    rw [sum_zpow]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · have h2 : (ℓ : ℤ) ∣ i - m := by
        have := dvd_sub h hnm
        rwa [sub_sub_sub_cancel_right] at this
      rw [Finset.mem_Icc] at hi hm
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
      omega
    · rintro rfl
      exact hnm
  simp only [weightIdempotent, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have e2 : ∀ i ∈ Finset.Icc 1 ℓ, (∑ j ∈ Finset.range ℓ, ((ζ : k) ^ (-(2 * n * j) : ℤ) *
      ((ℓ : k)⁻¹ * (ζ : k) ^ (2 * i * j : ℤ))) • K ζ ℓ ^ i) = if i = m then K ζ ℓ ^ i else 0 := by
    intro i hi
    rw [← Finset.sum_smul]
    have e3 : (∑ j ∈ Finset.range ℓ, (ζ : k) ^ (-(2 * n * j) : ℤ) * ((ℓ : k)⁻¹ *
        (ζ : k) ^ (2 * i * j : ℤ))) = (ℓ : k)⁻¹ * if i = m then (ℓ : k) else 0 := by
      rw [← key i hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e3]
    split_ifs
    · rw [inv_mul_cancel₀ (natCast_ne_zero ζ ℓ), one_smul]
    · rw [mul_zero, zero_smul]
  rw [hK]
  refine Eq.symm ((Finset.sum_congr rfl e2).trans ?_)
  rw [Finset.sum_ite_eq' , if_pos hm]

omit hodd in
/-- The element `K` acts on the weight idempotent `π_j` as `ζ ^ (-2j)`. -/
theorem K_mul_weightIdempotent (j : ℤ) :
    K ζ ℓ * weightIdempotent ζ ℓ j = (ζ : k) ^ (-(2 * j) : ℤ) • weightIdempotent ζ ℓ j := by
  let f : ℕ → SmallSlTwo ζ ℓ := fun i => (ζ : k) ^ (2 * i * j : ℤ) • K ζ ℓ ^ i
  have key : ∀ n, ∑ i ∈ Finset.Icc 1 n, f (i + 1) + f 1 =
      ∑ i ∈ Finset.Icc 1 n, f i + f (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ← ih]
      abel
  have h1 : f (ℓ + 1) = f 1 := by
    have e : (ζ : k) ^ (2 * (ℓ + 1 : ℕ) * j : ℤ) = (ζ : k) ^ (2 * (1 : ℕ) * j : ℤ) := by
      rw [show (2 * (ℓ + 1 : ℕ) * j : ℤ) = ℓ * (2 * j) + 2 * (1 : ℕ) * j by push_cast; ring,
        zpow_add₀ ζ.ne_zero, zpow_eq_one ζ ℓ (Dvd.intro _ rfl), one_mul]
    simp only [f, e]
    rw [pow_succ, K_pow, one_mul, pow_one]
  have h2 := key ℓ
  rw [h1, add_left_inj] at h2
  have h3 : ∀ i : ℕ, K ζ ℓ * ((ζ : k) ^ (2 * i * j : ℤ) • K ζ ℓ ^ i) =
      (ζ : k) ^ (-(2 * j) : ℤ) • f (i + 1) := fun i => by
    simp only [f]
    rw [mul_smul_comm, ← pow_succ', smul_smul, ← zpow_add₀ ζ.ne_zero]
    congr 2
    push_cast
    ring
  rw [weightIdempotent, mul_smul_comm, Finset.mul_sum]
  simp only [h3]
  rw [← Finset.smul_sum, h2, smul_comm]

end Published2.SmallSlTwo
