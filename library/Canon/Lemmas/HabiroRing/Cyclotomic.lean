/-
Cyclotomic polynomials and the polynomials `(q)_n`.
-/
import Canon.Lemmas.HabiroRing.QPochhammer
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# Cyclotomic polynomials and the polynomials `(q)_n`

The arithmetic of `ℤ[q]` behind the injectivity theorems for the Habiro ring.

* `qPochhammer_eq_prod_cyclotomic_pow`: `(q)_N = (-1)^N ∏_{1 ≤ d ≤ N} Φ_d ^ ⌊N/d⌋`, with the
  consequences `cyclotomic_pow_dvd_qPochhammer` and `qPochhammer_dvd_of_cyclotomic_pow_dvd`.
* `exists_C_dvd_cyclotomic_mul_prime_pow_sub`: `Φ_{n p^e} ≡ Φ_n ^ c` modulo a prime `p`, with
  `p ^ e ≤ 2 c`; membership forms `cyclotomic_mul_prime_pow_mem_span_pair` and
  `exists_cyclotomic_pow_mem_span_pair`.
* `dvd_of_forall_exists_mem_span_pair`: a polynomial lying in the ideals `(c, g)`, `g` monic, for
  integers `c` of unbounded absolute value is divisible by `g`.
* `cyclotomic_dvd_of_aeval_eq_zero`, `cyclotomic_pow_dvd_of_X_sub_C_pow_dvd_map`: vanishing (to
  order `i`) at a primitive `n`-th root of unity in characteristic zero means divisibility by
  `Φ_n` (by `Φ_n ^ i`).

## Coherent sequences

An element of the Habiro ring is represented by a sequence of polynomials `P N`, one for each
level `N`, with `P N ≡ P M` modulo `(q)_M` for `M ≤ N`. The last section proves, for such *coherent*
sequences, the divisibility statements behind the injectivity theorems of Habiro's cyclotomic
completion. Say that `P` vanishes to infinite order at `Φ_n` if `Φ_n ^ j ∣ P (j * n)` for all
`j`.

* `forall_cyclotomic_pow_dvd_iff`: vanishing to infinite order at `Φ_n` is equivalent to
  vanishing to infinite order at `Φ_1 = q - 1`, for every `n ≥ 1`.
* `qPochhammer_dvd_of_forall_cyclotomic_pow_dvd`: a sequence vanishing to infinite order at
  every `Φ_n` has `(q)_N ∣ P N` for all `N`.
* `cyclotomic_pow_dvd_of_infinite`: if `Φ_m ∣ P m` for infinitely many `m` of the form
  `n p^e`, with `p` prime and `e ≥ 1`, then `P` vanishes to infinite order at `Φ_n`.
-/

namespace HabiroRingB

open Polynomial

/-! ### The factorisation of `(q)_N` -/

/-- `(q)_n = (-1)^n (q - 1)(q² - 1)⋯(qⁿ - 1)`. -/
theorem qPochhammer_eq_neg_one_pow_mul_prod (n : ℕ) :
    qPochhammer n = (-1) ^ n * ∏ i ∈ Finset.range n, ((X : ℤ[X]) ^ (i + 1) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ, ih, Finset.prod_range_succ]
    ring

/-- `(q)_N = (-1)^N ∏_{1 ≤ d ≤ N} Φ_d ^ ⌊N/d⌋`. -/
theorem qPochhammer_eq_prod_cyclotomic_pow (N : ℕ) :
    qPochhammer N = (-1) ^ N * ∏ d ∈ Finset.Icc 1 N, cyclotomic d ℤ ^ (N / d) := by
  rw [qPochhammer_eq_neg_one_pow_mul_prod]
  congr 1
  have h1 : ∀ i ∈ Finset.range N, ((X : ℤ[X]) ^ (i + 1) - 1) =
      ∏ d ∈ (i + 1).divisors, cyclotomic d ℤ := fun i _ =>
    (prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos i) ℤ).symm
  rw [Finset.prod_congr rfl h1,
    Finset.prod_comm' (s' := fun d => (Finset.range N).filter fun i => d ∣ i + 1)
      (t' := Finset.Icc 1 N)]
  · refine Finset.prod_congr rfl fun d _ => ?_
    rw [Finset.prod_const, Nat.card_multiples]
  · intro i d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hd, -⟩
      exact ⟨⟨hi, hd⟩, Nat.pos_of_dvd_of_pos hd (Nat.succ_pos i),
        (Nat.le_of_dvd (Nat.succ_pos i) hd).trans hi⟩
    · rintro ⟨⟨hi, hd⟩, -⟩
      exact ⟨hi, hd, Nat.succ_ne_zero i⟩

/-- `Φ_d ^ j` divides `(q)_N` as soon as `j * d ≤ N`. -/
theorem cyclotomic_pow_dvd_qPochhammer {d j N : ℕ} (hd : 0 < d) (h : j * d ≤ N) :
    cyclotomic d ℤ ^ j ∣ qPochhammer N := by
  rw [qPochhammer_eq_prod_cyclotomic_pow]
  refine Dvd.dvd.mul_left ?_ _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hdN : d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hd, (Nat.le_mul_of_pos_left d hj).trans h⟩
  exact (pow_dvd_pow _ ((Nat.le_div_iff_mul_le hd).mpr h)).trans (Finset.dvd_prod_of_mem _ hdN)

/-- Distinct cyclotomic polynomials over `ℤ` have no common divisors but units. -/
theorem isRelPrime_cyclotomic {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hde : d ≠ e) :
    IsRelPrime (cyclotomic d ℤ) (cyclotomic e ℤ) := by
  rw [(cyclotomic.irreducible hd).isRelPrime_iff_not_dvd]
  intro h
  exact hde (cyclotomic_injective (R := ℤ) (eq_of_monic_of_associated (cyclotomic.monic d ℤ)
    (cyclotomic.monic e ℤ) ((cyclotomic.irreducible hd).associated_of_dvd
      (cyclotomic.irreducible he) h)))

/-- A polynomial divisible by `Φ_d ^ ⌊N/d⌋` for every `1 ≤ d ≤ N` is divisible by `(q)_N`. -/
theorem qPochhammer_dvd_of_cyclotomic_pow_dvd {N : ℕ} {P : ℤ[X]}
    (h : ∀ d ∈ Finset.Icc 1 N, cyclotomic d ℤ ^ (N / d) ∣ P) : qPochhammer N ∣ P := by
  rw [qPochhammer_eq_prod_cyclotomic_pow]
  have hu : IsUnit ((-1 : ℤ[X]) ^ N) := (isUnit_one.neg).pow N
  rw [hu.mul_left_dvd]
  refine Finset.prod_dvd_of_isRelPrime (fun d hd e he hde => ?_) h
  exact (isRelPrime_cyclotomic (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp he).1 hde).pow

/-! ### Congruences modulo a prime -/

/-- For a prime `p` and `e ≥ 1`, over `ℤ/p` the polynomial `Φ_{n p^e}` is a power `Φ_n ^ c`
with `p ^ e ≤ 2 c`. -/
theorem exists_cyclotomic_mul_prime_pow_eq_pow_zmod {p : ℕ} [hp : Fact p.Prime] (n : ℕ) {e : ℕ}
    (he : 0 < e) : ∃ c : ℕ, p ^ e ≤ 2 * c ∧
      cyclotomic (n * p ^ e) (ZMod p) = cyclotomic n (ZMod p) ^ c := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one]
    by_cases hn : p ∣ n
    · exact ⟨p, by omega, cyclotomic_mul_prime_dvd_eq_pow (ZMod p) hn⟩
    · exact ⟨p - 1, by have := hp.out.two_le; omega,
        cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) hn⟩
  | succ e he ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * p, ?_, ?_⟩
    · calc p ^ (e + 1) = p ^ e * p := pow_succ _ _
        _ ≤ 2 * c * p := Nat.mul_le_mul_right _ hc
        _ = 2 * (c * p) := by ring
    · have hdvd : p ∣ n * p ^ e := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) n
      rw [pow_succ, ← mul_assoc, cyclotomic_mul_prime_dvd_eq_pow (ZMod p) hdvd, h, pow_mul]

/-- For a prime `p` and `e ≥ 1`, `Φ_{n p^e} ≡ Φ_n ^ c` modulo `p` in `ℤ[q]` for some `c` with
`p ^ e ≤ 2 c`. -/
theorem exists_C_dvd_cyclotomic_mul_prime_pow_sub {p : ℕ} (hp : p.Prime) (n : ℕ) {e : ℕ}
    (he : 0 < e) : ∃ c : ℕ, p ^ e ≤ 2 * c ∧
      C (p : ℤ) ∣ cyclotomic (n * p ^ e) ℤ - cyclotomic n ℤ ^ c := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, h⟩ := exists_cyclotomic_mul_prime_pow_eq_pow_zmod (p := p) n he
  refine ⟨c, hc, (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : (cyclotomic (n * p ^ e) ℤ - cyclotomic n ℤ ^ c).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_cyclotomic, map_cyclotomic, h, sub_self]
  have h3 : ((cyclotomic (n * p ^ e) ℤ - cyclotomic n ℤ ^ c).map
      (Int.castRingHom (ZMod p))).coeff i = 0 := by rw [h2, coeff_zero]
  rwa [coeff_map, eq_intCast] at h3

/-! ### Ideals generated by an integer and a polynomial -/

/-- If `x ∈ (a, g)` then `x ^ (s + j) ∈ (a ^ s, g ^ j)`. -/
theorem pow_add_mem_span_pair {R : Type*} [CommRing R] {x a g : R} (h : x ∈ Ideal.span {a, g})
    (s j : ℕ) : x ^ (s + j) ∈ Ideal.span {a ^ s, g ^ j} := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp h
  refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := s) (n := j) ?_ ?_ (by omega)
  · rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- If `u i ∈ (c i, g)` for all `i` then `∏ u i ∈ (∏ c i, g)`. -/
theorem prod_mem_span_pair {R ι : Type*} [CommRing R] {g : R} (T : Finset ι) (u c : ι → R)
    (h : ∀ i ∈ T, u i ∈ Ideal.span {c i, g}) :
    ∏ i ∈ T, u i ∈ Ideal.span {∏ i ∈ T, c i, g} := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Ideal.subset_span (Set.mem_insert (1 : R) {g})
  | insert a T ha ih =>
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp (h a (Finset.mem_insert_self a T))
    obtain ⟨z, w, hzw⟩ := Ideal.mem_span_pair.mp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.mem_span_pair]
    exact ⟨x * z, x * c a * w + y * z * ∏ i ∈ T, c i + y * w * g, by rw [← hxy, ← hzw]; ring⟩

/-- For a prime `p`, `e ≥ 1` and `2 j ≤ p ^ e`, the polynomial `Φ_{n p^e}` lies in the ideal
`(p, Φ_n ^ j)` of `ℤ[q]`. -/
theorem cyclotomic_mul_prime_pow_mem_span_pair {p : ℕ} (hp : p.Prime) (n : ℕ) {e j : ℕ}
    (he : 0 < e) (hj : 2 * j ≤ p ^ e) :
    cyclotomic (n * p ^ e) ℤ ∈ Ideal.span {C (p : ℤ), cyclotomic n ℤ ^ j} := by
  obtain ⟨c, hc, w, hw⟩ := exists_C_dvd_cyclotomic_mul_prime_pow_sub hp n he
  rw [Ideal.mem_span_pair]
  refine ⟨w, cyclotomic n ℤ ^ (c - j), ?_⟩
  rw [← pow_add, Nat.sub_add_cancel (by omega)]
  linear_combination -hw

/-- For a prime `p`, some power of `Φ_n` lies in the ideal `(p, Φ_{n p})` of `ℤ[q]`. -/
theorem exists_cyclotomic_pow_mem_span_pair {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ c : ℕ, cyclotomic n ℤ ^ c ∈ Ideal.span {C (p : ℤ), cyclotomic (n * p) ℤ} := by
  obtain ⟨c, -, w, hw⟩ := exists_C_dvd_cyclotomic_mul_prime_pow_sub hp n (e := 1) one_pos
  rw [pow_one] at hw
  exact ⟨c, Ideal.mem_span_pair.mpr ⟨-w, 1, by linear_combination hw⟩⟩

/-- A polynomial `u` lying in the ideals `(c, g)` of `ℤ[q]` for integers `c` of unbounded
absolute value, with `g` monic, is divisible by `g`: the remainder of `u` modulo `g` has
coefficients divisible by all these `c`. -/
theorem dvd_of_forall_exists_mem_span_pair {g u : ℤ[X]} (hg : g.Monic)
    (h : ∀ B : ℕ, ∃ c : ℤ, (B : ℤ) < |c| ∧ u ∈ Ideal.span {C c, g}) : g ∣ u := by
  rw [← modByMonic_eq_zero_iff_dvd hg]
  ext k
  rw [coeff_zero]
  obtain ⟨c, hc, hu⟩ := h ((u %ₘ g).coeff k).natAbs
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hu
  have h1 : (u %ₘ g).coeff k = c * (a %ₘ g).coeff k := by
    rw [← hab, add_modByMonic, mul_self_modByMonic hg, add_zero, mul_comm a, ← smul_eq_C_mul,
      smul_modByMonic, coeff_smul, smul_eq_mul]
  refine Int.eq_zero_of_abs_lt_dvd (m := |c|) ((abs_dvd c _).mpr ⟨_, h1⟩) ?_
  rwa [Int.abs_eq_natAbs]

/-! ### Vanishing at roots of unity -/

/-- A polynomial over `ℤ` vanishing at a primitive `n`-th root of unity of a field of
characteristic zero is divisible by `Φ_n`. -/
theorem cyclotomic_dvd_of_aeval_eq_zero {K : Type*} [Field K] [CharZero K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {P : ℤ[X]} (h : aeval ζ P = 0) :
    cyclotomic n ℤ ∣ P := by
  rw [cyclotomic_eq_minpoly hζ hn]
  exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) h

/-- A polynomial over `ℤ` vanishing to order `i` at a primitive `n`-th root of unity of a field
of characteristic zero is divisible by `Φ_n ^ i`. -/
theorem cyclotomic_pow_dvd_of_X_sub_C_pow_dvd_map {K : Type*} [Field K] [CharZero K] {ζ : K}
    {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (i : ℕ) {P : ℤ[X]}
    (h : (X - C ζ) ^ i ∣ P.map (Int.castRingHom K)) : cyclotomic n ℤ ^ i ∣ P := by
  induction i generalizing P with
  | zero => simp
  | succ i ih =>
    have h1 : aeval ζ P = 0 := by
      have h2 : (X - C ζ) ∣ P.map (Int.castRingHom K) :=
        (dvd_pow_self _ (Nat.succ_ne_zero i)).trans h
      rw [dvd_iff_isRoot] at h2
      simpa [aeval_def, eval₂_eq_eval_map] using h2
    obtain ⟨P', rfl⟩ := cyclotomic_dvd_of_aeval_eq_zero hζ hn h1
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih ?_)
    rw [Polynomial.map_mul, map_cyclotomic] at h
    obtain ⟨u, hu⟩ : (X - C ζ) ∣ cyclotomic n K := dvd_iff_isRoot.mpr (hζ.isRoot_cyclotomic hn)
    have hu' : ¬ (X - C ζ) ∣ u := by
      rintro ⟨w, hw⟩
      have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
      have hsq : Squarefree (cyclotomic n K) := (separable_cyclotomic n K).squarefree
      exact not_isUnit_X_sub_C ζ (hsq (X - C ζ) ⟨w, by rw [hu, hw]; ring⟩)
    rw [hu, mul_assoc, pow_succ', mul_dvd_mul_iff_left (X_sub_C_ne_zero ζ)] at h
    exact (prime_X_sub_C ζ).pow_dvd_of_dvd_mul_left i hu' h

/-! ### Coherent sequences of polynomials -/

section Coherent

variable {P : ℕ → ℤ[X]}

/-- Along a coherent sequence, divisibility by `Φ_n ^ j` does not depend on the level
`≥ j * n`. -/
theorem cyclotomic_pow_dvd_iff_of_le (hP : ∀ M N, M ≤ N → qPochhammer M ∣ P N - P M)
    {n j M N : ℕ} (hn : 0 < n) (hM : j * n ≤ M) (hMN : M ≤ N) :
    cyclotomic n ℤ ^ j ∣ P N ↔ cyclotomic n ℤ ^ j ∣ P M := by
  have h := (cyclotomic_pow_dvd_qPochhammer hn hM).trans (hP M N hMN)
  exact ⟨fun h' => by simpa using dvd_sub h' h, fun h' => by simpa using dvd_add h h'⟩

/-- If a power of `Φ_m` lies in the ideal `(p, Φ_n)` for an integer `p > 1`, then a coherent
sequence vanishing to infinite order at `Φ_m` vanishes to infinite order at `Φ_n`. -/
theorem cyclotomic_pow_dvd_of_pow_mem_span_pair
    (hP : ∀ M N, M ≤ N → qPochhammer M ∣ P N - P M) {m n p c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : 1 < p) (hmn : cyclotomic m ℤ ^ c ∈ Ideal.span {C (p : ℤ), cyclotomic n ℤ})
    (hV : ∀ j, cyclotomic m ℤ ^ j ∣ P (j * m)) (j : ℕ) : cyclotomic n ℤ ^ j ∣ P (j * n) := by
  refine dvd_of_forall_exists_mem_span_pair ((cyclotomic.monic n ℤ).pow j) fun B =>
    ⟨(p : ℤ) ^ B, ?_, ?_⟩
  · rw [abs_pow, Nat.abs_cast]
    exact_mod_cast Nat.lt_pow_self hp
  · have h1 : cyclotomic m ℤ ^ (c * (B + j)) ∣ P (max (c * (B + j) * m) (j * n)) :=
      (cyclotomic_pow_dvd_iff_of_le hP hm le_rfl (le_max_left _ _)).mpr (hV _)
    have h2 := pow_add_mem_span_pair hmn B j
    rw [← pow_mul] at h2
    have h3 := Ideal.mem_of_dvd _ h1 h2
    have h4 : P (max (c * (B + j) * m) (j * n)) - P (j * n) ∈
        Ideal.span {C (p : ℤ) ^ B, cyclotomic n ℤ ^ j} :=
      Ideal.mem_of_dvd _ ((cyclotomic_pow_dvd_qPochhammer hn le_rfl).trans
        (hP _ _ (le_max_right _ _))) (Ideal.subset_span (by simp))
    have h5 := sub_mem h3 h4
    rwa [sub_sub_cancel, ← C_pow] at h5

/-- A coherent sequence vanishes to infinite order at `Φ_n`, `n ≥ 1`, if and only if it does
at `Φ_1 = q - 1`: one passes between `n` and `n p`, `p` prime, using `Φ_{n p} ≡ Φ_n ^ c`
modulo `p`. -/
theorem forall_cyclotomic_pow_dvd_iff (hP : ∀ M N, M ≤ N → qPochhammer M ∣ P N - P M) {n : ℕ}
    (hn : 0 < n) :
    (∀ j, cyclotomic n ℤ ^ j ∣ P (j * n)) ↔ ∀ j, cyclotomic 1 ℤ ^ j ∣ P (j * 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · rfl
    have hp : n.minFac.Prime := Nat.minFac_prime hn1
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
    have hkn : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left hk0 hp.one_lt
    rw [← ih k hkn hk0]
    have hn' : n = k * n.minFac := by rw [mul_comm]; exact hk
    obtain ⟨c, hc⟩ := exists_cyclotomic_pow_mem_span_pair hp k
    have hdown := cyclotomic_mul_prime_pow_mem_span_pair hp k (e := 1) (j := 1) one_pos
      (by rw [pow_one]; exact hp.two_le)
    rw [pow_one, pow_one, ← hn'] at hdown
    rw [← hn'] at hc
    exact ⟨fun h => cyclotomic_pow_dvd_of_pow_mem_span_pair hP hn hk0 hp.one_lt
        (c := 1) (by rwa [pow_one]) h,
      fun h => cyclotomic_pow_dvd_of_pow_mem_span_pair hP hk0 hn hp.one_lt hc h⟩

/-- A coherent sequence vanishing to infinite order at every `Φ_n` is divisible by `(q)_N` at
each level `N`. -/
theorem qPochhammer_dvd_of_forall_cyclotomic_pow_dvd
    (hP : ∀ M N, M ≤ N → qPochhammer M ∣ P N - P M)
    (hV : ∀ n, 0 < n → ∀ j, cyclotomic n ℤ ^ j ∣ P (j * n)) (N : ℕ) : qPochhammer N ∣ P N := by
  refine qPochhammer_dvd_of_cyclotomic_pow_dvd fun d hd => ?_
  obtain ⟨hd1, -⟩ := Finset.mem_Icc.mp hd
  exact (cyclotomic_pow_dvd_iff_of_le hP hd1 le_rfl (Nat.div_mul_le_self N d)).mpr
    (hV d hd1 (N / d))

/-- The limit point argument: a coherent sequence divisible by `Φ_m` at level `m` for
infinitely many `m` of the form `n p^e`, with `p` prime and `e ≥ 1`, vanishes to infinite
order at `Φ_n`. -/
theorem cyclotomic_pow_dvd_of_infinite (hP : ∀ M N, M ≤ N → qPochhammer M ∣ P N - P M) {n : ℕ}
    (hn : 0 < n) {S : Set ℕ} (hS : S.Infinite)
    (hadj : ∀ m ∈ S, ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = n * p ^ e)
    (hE : ∀ m ∈ S, cyclotomic m ℤ ∣ P m) (j : ℕ) : cyclotomic n ℤ ^ j ∣ P (j * n) := by
  choose! p e hpe using hadj
  refine dvd_of_forall_exists_mem_span_pair ((cyclotomic.monic n ℤ).pow j) fun B => ?_
  have hS' : (S \ (Finset.range (2 * n * j) : Set ℕ)).Infinite :=
    hS.sdiff (Finset.finite_toSet _)
  obtain ⟨T, hTS, hTcard⟩ := hS'.exists_subset_card_eq (B + 1)
  have hT : ∀ m ∈ T, m ∈ S ∧ 2 * n * j ≤ m := fun m hm => by
    have := hTS hm
    simpa using this
  have hpos : ∀ m ∈ T, 0 < m := fun m hm => by
    obtain ⟨hp, he, hm'⟩ := hpe m (hT m hm).1
    rw [hm']
    exact Nat.mul_pos hn (pow_pos hp.pos _)
  refine ⟨∏ m ∈ T, (p m : ℤ), ?_, ?_⟩
  · rw [← Nat.cast_prod, Nat.abs_cast]
    have h2 : 2 ^ (B + 1) ≤ ∏ m ∈ T, p m := by
      rw [← hTcard]
      exact Finset.pow_card_le_prod T p 2 fun m hm => (hpe m (hT m hm).1).1.two_le
    have h3 : B < 2 ^ (B + 1) :=
      Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact_mod_cast h3.trans_le h2
  · have h1 : ∏ m ∈ T, cyclotomic m ℤ ∈
        Ideal.span {∏ m ∈ T, C (p m : ℤ), cyclotomic n ℤ ^ j} := by
      refine prod_mem_span_pair T _ _ fun m hm => ?_
      obtain ⟨hp, he, hm'⟩ := hpe m (hT m hm).1
      have hj : 2 * j ≤ p m ^ e m := by
        have h := (hT m hm).2
        rw [hm', mul_comm 2 n, mul_assoc] at h
        exact Nat.le_of_mul_le_mul_left h hn
      have := cyclotomic_mul_prime_pow_mem_span_pair hp n he hj
      rwa [← hm'] at this
    have h2 : ∏ m ∈ T, cyclotomic m ℤ ∣ P (max (T.sup id) (j * n)) := by
      refine Finset.prod_dvd_of_isRelPrime (fun a ha b hb hab =>
        isRelPrime_cyclotomic (hpos a ha) (hpos b hb) hab) fun m hm => ?_
      have hle : m ≤ max (T.sup id) (j * n) :=
        (Finset.le_sup (f := id) hm).trans (le_max_left _ _)
      have := (cyclotomic_pow_dvd_iff_of_le hP (j := 1) (hpos m hm) (by rw [one_mul]) hle).mpr
        (by rw [pow_one]; exact hE m (hT m hm).1)
      rwa [pow_one] at this
    have h3 := Ideal.mem_of_dvd _ h2 h1
    have h4 : P (max (T.sup id) (j * n)) - P (j * n) ∈
        Ideal.span {∏ m ∈ T, C (p m : ℤ), cyclotomic n ℤ ^ j} :=
      Ideal.mem_of_dvd _ ((cyclotomic_pow_dvd_qPochhammer hn le_rfl).trans
        (hP _ _ (le_max_right _ _))) (Ideal.subset_span (by simp))
    have h5 := sub_mem h3 h4
    rwa [sub_sub_cancel, ← map_prod] at h5

end Coherent

end HabiroRingB
