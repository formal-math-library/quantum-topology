/-
Injectivity of the Taylor expansions and of the evaluation maps of the Habiro ring.
-/
import Canon.Lemmas.HabiroRing.Basic
import Canon.Lemmas.HabiroRing.Cyclotomic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Injectivity theorems for the Habiro ring

* `taylor_injective` (Habiro, *Cyclotomic completions of polynomial rings*, Theorem 5.2): the
  Taylor expansion `ι_ζ` at a root of unity `ζ` of a domain of characteristic zero is
  injective. Consequently the Habiro ring is an integral domain (`instIsDomain`).
* `eq_zero_of_forall_eval_eq_zero` (Theorem 6.3 of the same paper, in its limit point form): an
  element vanishing at infinitely many roots of unity `ζ` adjacent to a fixed root of unity
  `ξ`, that is with `ζ ξ⁻¹` of prime power order, is zero.
* `eq_of_forall_eval_eq`: an element is determined by its values at the complex roots of
  unity.
-/

namespace HabiroRingB

open Polynomial

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- Over a field of characteristic zero, an element of the Habiro ring whose Taylor expansion
at a root of unity vanishes is zero. -/
theorem eq_zero_of_taylor_eq_zero {ζ : K} (hζ : IsOfFinOrder ζ) {f : HabiroRingB}
    (h : taylor ζ hζ f = 0) : f = 0 := by
  obtain ⟨P, hP, hcoh⟩ := exists_coherent f
  have hn : 0 < orderOf ζ := orderOf_pos_iff.mpr hζ
  have hV : ∀ j, cyclotomic (orderOf ζ) ℤ ^ j ∣ P (j * orderOf ζ) := fun j => by
    refine cyclotomic_pow_dvd_of_X_sub_C_pow_dvd_map (IsPrimitiveRoot.orderOf ζ) hn j ?_
    rw [X_sub_C_pow_dvd_iff, ← taylor_apply, X_pow_dvd_iff]
    intro d hd
    rw [← coeff_taylor_eq hζ (Nat.mul_le_mul_right _ (by omega : d + 1 ≤ j)) (hP _), h, map_zero]
  have hV1 := (forall_cyclotomic_pow_dvd_iff hcoh hn).mp hV
  exact eq_zero_of_forall_qPochhammer_dvd hP (qPochhammer_dvd_of_forall_cyclotomic_pow_dvd hcoh
    fun n hn' => (forall_cyclotomic_pow_dvd_iff hcoh hn').mpr hV1)

/-- An element of the Habiro ring vanishing at roots of unity of a field of characteristic
zero whose orders `m` form an infinite set of integers of the form `n p^e`, with `p` prime and
`e ≥ 1`, is zero. -/
theorem eq_zero_of_infinite_of_eval_eq_zero {n : ℕ} (hn : 0 < n) {S : Set ℕ} (hS : S.Infinite)
    (hadj : ∀ m ∈ S, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = n * p ^ e) {f : HabiroRingB}
    (h : ∀ m ∈ S, ∃ (ζ : K) (hζ : IsOfFinOrder ζ), orderOf ζ = m ∧ eval ζ hζ f = 0) : f = 0 := by
  obtain ⟨P, hP, hcoh⟩ := exists_coherent f
  have hE : ∀ m ∈ S, cyclotomic m ℤ ∣ P m := fun m hm => by
    obtain ⟨ζ, hζ, rfl, hζf⟩ := h m hm
    rw [eval_eq_aeval hζ le_rfl (hP _)] at hζf
    exact cyclotomic_dvd_of_aeval_eq_zero (IsPrimitiveRoot.orderOf ζ) (orderOf_pos_iff.mpr hζ) hζf
  have hV1 := (forall_cyclotomic_pow_dvd_iff hcoh hn).mp
    (cyclotomic_pow_dvd_of_infinite hcoh hn hS hadj hE)
  exact eq_zero_of_forall_qPochhammer_dvd hP (qPochhammer_dvd_of_forall_cyclotomic_pow_dvd hcoh
    fun n hn' => (forall_cyclotomic_pow_dvd_iff hcoh hn').mpr hV1)

end Field

/-! ### Taylor expansions -/

/-- **Habiro's Theorem 5.2** (Cyclotomic completions of polynomial rings): the Taylor
expansion `ι_ζ` of the Habiro ring at a root of unity `ζ` of an integral domain of
characteristic zero is injective. -/
theorem taylor_injective {A : Type*} [CommRing A] [IsDomain A] [CharZero A] {ζ : A}
    (hζ : IsOfFinOrder ζ) : Function.Injective (taylor ζ hζ) := by
  have : CharZero (FractionRing A) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective A (FractionRing A))
  have hφζ : IsOfFinOrder (algebraMap A (FractionRing A) ζ) :=
    (algebraMap A (FractionRing A)).toMonoidHom.isOfFinOrder hζ
  refine (injective_iff_map_eq_zero (taylor ζ hζ)).mpr fun f hf => ?_
  refine eq_zero_of_taylor_eq_zero hφζ ?_
  rw [← map_taylor (algebraMap A (FractionRing A)) hζ hφζ, hf, map_zero]

/-- The Habiro ring is an integral domain: it embeds into `ℤ[[q - 1]]`. -/
instance instIsDomain : IsDomain HabiroRingB :=
  Function.Injective.isDomain (taylor (1 : ℤ) IsOfFinOrder.one)
    (taylor_injective IsOfFinOrder.one)

/-! ### Evaluations -/

/-- If `m ∣ n p^e`, `n ∣ m p^e` and `n < m` for a prime `p`, then `m = n p^e'` with
`e' ≥ 1`. -/
theorem exists_eq_mul_prime_pow_of_dvd {m n p e : ℕ} (hp : p.Prime) (hnm : n < m)
    (h1 : m ∣ n * p ^ e) (h2 : n ∣ m * p ^ e) : ∃ e' : ℕ, 0 < e' ∧ m = n * p ^ e' := by
  obtain ⟨m', n', hcop, hm, hn⟩ := Nat.exists_coprime m n
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n (by omega)
  have h1' : m' ∣ p ^ e := by
    refine hcop.dvd_of_dvd_mul_left ?_
    have : m' * Nat.gcd m n ∣ n' * p ^ e * Nat.gcd m n := by
      rw [← hm, mul_right_comm, ← hn]
      exact h1
    exact Nat.dvd_of_mul_dvd_mul_right hg this
  have h2' : n' ∣ p ^ e := by
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    have : n' * Nat.gcd m n ∣ m' * p ^ e * Nat.gcd m n := by
      rw [← hn, mul_right_comm, ← hm]
      exact h2
    exact Nat.dvd_of_mul_dvd_mul_right hg this
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h1'
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp h2'
  have hba : b < a := by
    have : p ^ b * Nat.gcd m n < p ^ a * Nat.gcd m n := by rw [← hm, ← hn]; exact hnm
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (Nat.lt_of_mul_lt_mul_right this)
  have hb : b = 0 := by
    by_contra hb
    have hpd : p ∣ Nat.gcd (p ^ a) (p ^ b) :=
      Nat.dvd_gcd (dvd_pow_self p (by omega)) (dvd_pow_self p hb)
    rw [Nat.Coprime.gcd_eq_one hcop] at hpd
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpd)
  refine ⟨a, by omega, ?_⟩
  rw [hb, pow_zero, one_mul] at hn
  rw [hm, ← hn, mul_comm]

/-- If `ζ ξ⁻¹` has order `q` in a field and `ξ` has finite order, then `ord ζ ∣ ord ξ * q` and
`ord ξ ∣ ord ζ * q`. -/
theorem orderOf_dvd_mul_of_orderOf_mul_inv {K : Type*} [Field K] {ζ ξ : K} (hξ : IsOfFinOrder ξ)
    {q : ℕ} (h : orderOf (ζ * ξ⁻¹) = q) :
    orderOf ζ ∣ orderOf ξ * q ∧ orderOf ξ ∣ orderOf ζ * q := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    have := pow_orderOf_eq_one (0 : K)
    rw [zero_pow (orderOf_pos_iff.mpr hξ).ne'] at this
    exact zero_ne_one this
  have hω : (ζ * ξ⁻¹) ^ q = 1 := by rw [← h]; exact pow_orderOf_eq_one _
  have hζ : ζ * ξ⁻¹ * ξ = ζ := inv_mul_cancel_right₀ hξ0 ζ
  constructor
  · refine orderOf_dvd_of_pow_eq_one ?_
    calc ζ ^ (orderOf ξ * q) = (ζ * ξ⁻¹ * ξ) ^ (orderOf ξ * q) := by rw [hζ]
      _ = ((ζ * ξ⁻¹) ^ q) ^ orderOf ξ * (ξ ^ orderOf ξ) ^ q := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q]
      _ = 1 := by rw [hω, pow_orderOf_eq_one, one_pow, one_pow, one_mul]
  · refine orderOf_dvd_of_pow_eq_one ?_
    have h1 : ξ ^ (orderOf ζ * q) * (ζ * ξ⁻¹) ^ (orderOf ζ * q) = 1 := by
      rw [← mul_pow, mul_comm ξ, hζ, pow_mul, pow_orderOf_eq_one, one_pow]
    rwa [mul_comm (orderOf ζ) q, pow_mul (ζ * ξ⁻¹), hω, one_pow, mul_one, mul_comm q] at h1

/-- **Habiro's Theorem 6.3** (Cyclotomic completions of polynomial rings), in the limit point
form: let `ξ` be a root of unity of a field `K` of characteristic zero and `Z'` a set
containing infinitely many roots of unity `ζ` adjacent to `ξ`, that is with `ζ ξ⁻¹` of prime
power order. Then an element of the Habiro ring vanishing at all roots of unity in `Z'` is
zero. -/
theorem eq_zero_of_forall_eval_eq_zero {K : Type*} [Field K] [CharZero K] {Z' : Set K} {ξ : K}
    (hξ : IsOfFinOrder ξ)
    (hlim : {ζ | ζ ∈ Z' ∧ IsOfFinOrder ζ ∧
      ∃ p e : ℕ, p.Prime ∧ orderOf (ζ * ξ⁻¹) = p ^ e}.Infinite)
    {f : HabiroRingB} (h : ∀ ζ ∈ Z', ∀ hζ : IsOfFinOrder ζ, eval ζ hζ f = 0) : f = 0 := by
  have himg : (orderOf '' {ζ | ζ ∈ Z' ∧ IsOfFinOrder ζ ∧
      ∃ p e : ℕ, p.Prime ∧ orderOf (ζ * ξ⁻¹) = p ^ e}).Infinite := by
    intro hfin
    refine hlim (Set.Finite.of_finite_fibers orderOf hfin fun m hm => ?_)
    obtain ⟨ζ₀, hζ₀, rfl⟩ := hm
    have hpos : 0 < orderOf ζ₀ := orderOf_pos_iff.mpr hζ₀.2.1
    refine (Multiset.finite_toSet (nthRoots (orderOf ζ₀) (1 : K))).subset fun ζ hζ => ?_
    refine (mem_nthRoots hpos).mpr ?_
    rw [← hζ.2]
    exact pow_orderOf_eq_one ζ
  refine eq_zero_of_infinite_of_eval_eq_zero (K := K) (orderOf_pos_iff.mpr hξ)
    (himg.sdiff (Finset.finite_toSet (Finset.range (orderOf ξ + 1)))) ?_ ?_
  · rintro m ⟨⟨ζ, ⟨-, hζ, p, e, hp, hpe⟩, rfl⟩, hm⟩
    have hlt : orderOf ξ < orderOf ζ := by simpa using hm
    obtain ⟨h1, h2⟩ := orderOf_dvd_mul_of_orderOf_mul_inv hξ hpe
    obtain ⟨e', he', h'⟩ := exists_eq_mul_prime_pow_of_dvd hp hlt h1 h2
    exact ⟨p, e', hp, he', h'⟩
  · rintro m ⟨⟨ζ, ⟨hζZ, hζ, -⟩, rfl⟩, -⟩
    exact ⟨ζ, hζ, rfl, h ζ hζZ hζ⟩

/-- An element of the Habiro ring vanishing at all complex roots of unity whose order is
divisible by `d ≥ 1` is zero. -/
theorem eq_zero_of_forall_eval_eq_zero_of_dvd {d : ℕ} (hd : 0 < d) {f : HabiroRingB}
    (h : ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), d ∣ orderOf ζ → eval ζ hζ f = 0) : f = 0 := by
  refine eq_zero_of_infinite_of_eval_eq_zero (K := ℂ) hd
    (S := Set.range fun k : ℕ => d * 2 ^ (k + 1)) ?_ ?_ ?_
  · exact Set.infinite_range_of_injective fun a b hab =>
      Nat.succ_injective (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_left hd hab))
  · rintro m ⟨k, rfl⟩
    exact ⟨2, k + 1, Nat.prime_two, Nat.succ_pos k, rfl⟩
  · rintro m ⟨k, rfl⟩
    have hm : d * 2 ^ (k + 1) ≠ 0 := (Nat.mul_pos hd (pow_pos two_pos _)).ne'
    have hprim := Complex.isPrimitiveRoot_exp (d * 2 ^ (k + 1)) hm
    have hζ : IsOfFinOrder (Complex.exp (2 * Real.pi * Complex.I / (d * 2 ^ (k + 1) : ℕ))) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.pos_of_ne_zero hm, hprim.pow_eq_one⟩
    exact ⟨_, hζ, hprim.eq_orderOf.symm,
      h _ hζ (by rw [← hprim.eq_orderOf]; exact dvd_mul_right _ _)⟩

/-- **Habiro's Theorem 6.3**: an element of the Habiro ring is determined by its values at
the complex roots of unity. -/
theorem eq_of_forall_eval_eq {f g : HabiroRingB}
    (h : ∀ (ζ : ℂ) (hζ : IsOfFinOrder ζ), eval ζ hζ f = eval ζ hζ g) : f = g :=
  sub_eq_zero.mp <| eq_zero_of_forall_eval_eq_zero_of_dvd one_pos fun ζ hζ _ => by
    rw [map_sub, h ζ hζ, sub_self]

end HabiroRingB
