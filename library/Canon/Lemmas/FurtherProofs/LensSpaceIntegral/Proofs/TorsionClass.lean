/-
Lemmas only: the class and the Alexander polynomial of a lens space surgery from its torsion.
-/
import Canon.Lemmas.FloerLinks.Greene.FoldedPolynomial
import Canon.Lemmas.FloerLinks.Greene.TorsionCoefficients
import Canon.Lemmas.NumberTheory.DedekindInverse
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.LatticeClass

/-!
# The class and the polynomial from the torsion

For `q a ^ 2 ≡ -1` modulo `p` the torsion of `L(p, q)` at the roots of unity and Walker's `Γ` give
the periodised torsion coefficients of a knot with this surgery.  So its class `a` is on the Berge
list up to sign and inversion, its degree is at most `p / 2`, and its polynomial is determined.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_and_degree_le`
* `FurtherProofs.LensSpaceIntegral.exists_parameter_of_class`
* `FurtherProofs.LensSpaceIntegral.eq_of_torsion`
-/

open LaurentPolynomial
open scoped LaurentPolynomial

namespace FurtherProofs.LensSpaceIntegral

open Finset FloerLinks.Greene _root_.Greene

variable {p : ℕ} {q a : ℤ}

/-- The string of `L(p, q)` with the step `-q a`, inverse to a class `a` with `q a ^ 2 ≡ -1`. -/
theorem exists_string_of_class (hp : 2 ≤ p) {q : ℤ} (hq : IsCoprime (p : ℤ) q) {a : ℤ}
    (ha : (p : ℤ) ∣ q * a ^ 2 + 1) :
    ∃ (l : List ℤ) (m t u : ℤ), (∀ x ∈ l, (2 : ℤ) ≤ x) ∧ num l = p ∧
      dedekindSum (den l) p = dedekindSum q p ∧ m ^ 2 + den l = p * t ∧ m * a - 1 = p * u ∧
      m = -(q * a) := by
  obtain ⟨v, hv⟩ := ha
  have h0 : (0 : ℤ) < p := by omega
  obtain ⟨l, hl, hnum, hden⟩ := exists_string (p : ℤ) (q % p) (Int.emod_nonneg _ h0.ne')
    (Int.emod_lt_of_pos _ h0) (by
      obtain ⟨x, y, hxy⟩ := hq
      refine ⟨x + y * (q / p), y, ?_⟩
      linear_combination hxy + y * Int.emod_add_mul_ediv q p)
  refine ⟨l, -(q * a), q * v - q / p, -v, hl, hnum, ?_, ?_, ?_, rfl⟩
  · rw [hden]
    exact dedekindSum_congr (Int.mod_modEq q p)
  · rw [hden]
    linear_combination q * hv + Int.emod_add_mul_ediv q p
  · linear_combination -hv

/-- A periodic even function has every value on `[0, p / 2]`. -/
theorem exists_le_half_of_periodic_even [NeZero p] {A : Type*} {f : ℤ → A}
    (hf : Function.Periodic f (p : ℤ)) (he : ∀ i, f (-i) = f i) (i : ℤ) :
    ∃ j : ℕ, 2 * j ≤ p ∧ f j = f i := by
  have hlt := ZMod.val_lt (i : ZMod p)
  rcases le_or_gt (2 * (i : ZMod p).val) p with h | h
  · exact ⟨_, h, (apply_eq_of_periodic hf i).symm⟩
  · refine ⟨p - (i : ZMod p).val, by omega, ?_⟩
    rw [Nat.cast_sub hlt.le, sub_eq_neg_add, hf, he, ← apply_eq_of_periodic hf]

/-- A symmetric polynomial with the torsion and the `Γ` of the surgery has the periodised torsion
coefficients of the lattice. -/
theorem eq_latticeTorsion_of_torsion (hp : 2 ≤ p) {q a : ℤ} {l : List ℤ} {m t u : ℤ}
    (hl : ∀ x ∈ l, (2 : ℤ) ≤ x) (hnum : num l = p) (hm : m ^ 2 + den l = p * t)
    (hma : m * a - 1 = p * u) (hmq : m = -(q * a)) {Δ : ℤ[T;T⁻¹]}
    (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x) (hone : (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1)
    (hΓ : Casson.IsWalkerInvariant.gamma Δ = p * (dedekindSum (den l) p + dedekindSum 1 p))
    {ε : ℤˣ} {j : ℤ}
    (hA : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) *
      ((t : ℂ) ^ (q * a) - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2) (i : ℤ) :
    (periodicTorsion Δ p i : ℚ) = latticeTorsion l p m t i := by
  have : NeZero p := ⟨by omega⟩
  exact eq_latticeTorsion (c := fun i => ∑ k ∈ Δ.coeff.support,
      if (p : ℤ) ∣ k - i then Δ.coeff k else 0) hl hnum hp hm ⟨u, hma⟩ periodic_periodicTorsion
    periodicTorsion_neg (periodicTorsion_second_difference hsym hone) (ε := ε) (j := j)
    (fun ω hω _ => by
      have h0 : ω ≠ 0 := fun h => by simp [h, zero_pow (NeZero.ne p)] at hω
      have h := hA (Units.mk0 ω h0) (Units.ext (by simpa using hω))
      rw [← sum_folded_mul_zpow Δ (c := fun i => ∑ k ∈ Δ.coeff.support,
        if (p : ℤ) ∣ k - i then Δ.coeff k else 0) (fun _ => rfl)
        (show Units.mk0 ω h0 ^ p = 1 from Units.ext (by simpa using hω))] at h
      rw [show -m = q * a by rw [hmq, neg_neg]]
      simpa using h)
    (by rw [sum_periodicTorsion hsym hone, hΓ]) i

/-- **The class of a lens space surgery.**  If a symmetric polynomial of staircase shape has the
torsion of `L(p, q)` with the class `a` and `Γ = p (s(q, p) + s(1, p))`, the class is on the Berge
list and the degree is at most `p / 2`. -/
theorem exists_isBergeParameter_and_degree_le (hp : 2 ≤ p) {q : ℤ} (hq : IsCoprime (p : ℤ) q)
    {a : ℤ} (ha : (p : ℤ) ∣ q * a ^ 2 + 1) {Δ : ℤ[T;T⁻¹]} (hsym : ∀ x, Δ.coeff (-x) = Δ.coeff x)
    (hone : (∑ x ∈ Δ.coeff.support, Δ.coeff x) = 1) {g : ℕ}
    (hg : IsGreatest {x : ℤ | Δ.coeff x ≠ 0} g) (htop : Δ.coeff g = 1)
    (hval : ∀ x, Δ.coeff x = 0 ∨ Δ.coeff x = 1 ∨ Δ.coeff x = -1)
    (halt : ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
      (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0)
    {ε : ℤˣ} {j : ℤ}
    (hA : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) *
      ((t : ℂ) ^ (q * a) - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2)
    (hΓ : Casson.IsWalkerInvariant.gamma Δ = p * (dedekindSum q p + dedekindSum 1 p)) :
    (∃ k : ℤ, IsBergeParameter p k ∧
      ((p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1)) ∧
      ∀ i, Δ.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ) := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨l, m, t, u, hl, hnum, hden, hm, hma, hmq⟩ := exists_string_of_class hp hq ha
  have key : ∀ i, (periodicTorsion Δ p i : ℚ) = latticeTorsion l p m t i :=
    eq_latticeTorsion_of_torsion hp hl hnum hm hma hmq hsym hone (by rw [hden]; exact hΓ) hA
  have hT : ∀ i, 0 ≤ latticeTorsion l p m t i := fun i => by
    rw [← key]; exact_mod_cast periodicTorsion_nonneg hg htop hval halt i
  obtain ⟨i, hi⟩ := exists_latticeTorsion_eq_zero hl hnum hp hm hma hT
  obtain ⟨i₀, h₁, h₂⟩ := exists_le_half_of_periodic_even
    (periodic_periodicTorsion (Δ := Δ) (p := p)) periodicTorsion_neg i
  have h₃ : periodicTorsion Δ p i = 0 := by exact_mod_cast (key i).trans hi
  have hgp : 2 * g ≤ p := by
    have h₄ : g ≤ i₀ := (isLeast_torsionValue_eq_zero hg htop hval halt).2
      (Int.toNat_eq_zero.2 (((torsionValue_le_periodicTorsion hg htop hval halt _).trans_eq
        (h₂.trans h₃))))
    omega
  refine ⟨exists_isBergeParameter_of_latticeTorsion hl hnum hp hm hma hT
    (V := fun n => (torsionValue Δ n).toNat) (antitone_toNat_torsionValue hg htop hval halt)
    (isLeast_torsionValue_eq_zero hg htop hval halt) fun n hn => ?_, fun n hn => ?_⟩
  · rw [← key, periodicTorsion_eq_torsionValue hg hgp (by rw [Nat.abs_cast]; omega)]
    exact_mod_cast (Int.toNat_of_nonneg (torsionValue_nonneg hg htop hval halt n)).symm
  · have := abs_le_of_coeff_ne_zero hg hsym hn
    omega

/-- If `k₂` is `± k ^ ± 1` and `k` is `± a ^ ± 1` modulo `p`, then `k₂` is `± a ^ ± 1`. -/
theorem class_trans {k k₂ : ℤ}
    (h₂ : (p : ℤ) ∣ k₂ - k ∨ (p : ℤ) ∣ k₂ + k ∨ (p : ℤ) ∣ k₂ * k - 1 ∨ (p : ℤ) ∣ k₂ * k + 1)
    (h : (p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1) :
    (p : ℤ) ∣ k₂ - a ∨ (p : ℤ) ∣ k₂ + a ∨ (p : ℤ) ∣ k₂ * a - 1 ∨ (p : ℤ) ∣ k₂ * a + 1 := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_one, sub_eq_zero, add_eq_zero_iff_eq_neg] at h₂ h ⊢
  set x : ZMod p := (k₂ : ZMod p)
  set y : ZMod p := (k : ZMod p)
  set z : ZMod p := (a : ZMod p)
  -- the unknown one is `± z` or has product `± 1` with it
  rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> rcases h with h | h | h | h <;>
    first
      | simp [h₂, h]
      | simpa [h₂, h] using h₂
      | exact Or.inl (by linear_combination z * h₂ - x * h)
      | exact Or.inl (by linear_combination x * h - z * h₂)
      | exact Or.inr (Or.inl (by linear_combination z * h₂ - x * h))
      | exact Or.inr (Or.inl (by linear_combination x * h - z * h₂))
      | exact Or.inr (Or.inr (Or.inl (by linear_combination h₂ - x * h)))
      | exact Or.inr (Or.inr (Or.inl (by linear_combination x * h - h₂)))
      | exact Or.inr (Or.inr (Or.inr (by linear_combination h₂ - x * h)))
      | exact Or.inr (Or.inr (Or.inr (by linear_combination x * h - h₂)))

/-- A class congruent to `± a ^ ± 1` has a parameter `r`, congruent to `q` or its inverse, with
`r k ^ 2 ≡ -1`, and the pair `(k, r k)` is `± (a, q a)` up to the order. -/
theorem exists_parameter_of_class (hq : IsCoprime (p : ℤ) q) (ha : (p : ℤ) ∣ q * a ^ 2 + 1)
    {k : ℤ}
    (hk : (p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1) :
    ∃ (r : ℤ) (s : ℤˣ), (r = q ∨ q * r ≡ 1 [ZMOD p]) ∧ (p : ℤ) ∣ r * k ^ 2 + 1 ∧
      ((k ≡ s * a [ZMOD p] ∧ r * k ≡ s * (q * a) [ZMOD p]) ∨
        (k ≡ s * (q * a) [ZMOD p] ∧ r * k ≡ s * a [ZMOD p])) := by
  have same : ∀ s : ℤˣ, k ≡ s * a [ZMOD p] → (p : ℤ) ∣ q * k ^ 2 + 1 ∧
      k ≡ s * a [ZMOD p] ∧ q * k ≡ s * (q * a) [ZMOD p] := fun s h => by
    refine ⟨?_, h, (h.mul_left q).trans (by rw [mul_left_comm])⟩
    have e := ((h.pow 2).mul_left q).add_right 1
    rw [mul_pow, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, one_mul] at e
    exact Int.modEq_zero_iff_dvd.1 (e.trans (Int.modEq_zero_iff_dvd.2 ha))
  have swap : ∀ s : ℤˣ, k * a ≡ s [ZMOD p] → ∃ r : ℤ, q * r ≡ 1 [ZMOD p] ∧
      (p : ℤ) ∣ r * k ^ 2 + 1 ∧ k ≡ (-s : ℤˣ) * (q * a) [ZMOD p] ∧
        r * k ≡ (-s : ℤˣ) * a [ZMOD p] := fun s h => by
    obtain ⟨u, v, huv⟩ := hq
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.1 h
    have hk₁ : k ≡ (-s : ℤˣ) * (q * a) [ZMOD p] := Int.modEq_iff_dvd.2 ⟨-(q * a * d + k * c), by
      push_cast
      linear_combination -k * hc - q * a * hd⟩
    have hv : q * v ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨u, by linear_combination -huv⟩
    have hk₂ : v * k ≡ (-s : ℤˣ) * a [ZMOD p] := by
      refine (hk₁.mul_left v).trans ?_
      rw [show v * ((-s : ℤˣ) * (q * a)) = q * v * ((-s : ℤˣ) * a) by ring]
      simpa using hv.mul_right ((-s : ℤˣ) * a)
    refine ⟨v, hv, Int.modEq_zero_iff_dvd.1 ?_, hk₁, hk₂⟩
    have e := (hk₂.mul hk₁).add_right 1
    rw [show v * k * k = v * k ^ 2 by ring,
      show (-s : ℤˣ) * a * ((-s : ℤˣ) * (q * a)) = ((-s : ℤˣ) : ℤ) ^ 2 * (q * a ^ 2) by ring,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, one_mul] at e
    exact e.trans (Int.modEq_zero_iff_dvd.2 ⟨c, hc⟩)
  rcases hk with h | h | h | h
  · obtain ⟨h0, h1, h2⟩ := same 1 (by simpa using (Int.modEq_iff_dvd.2 h).symm)
    exact ⟨q, 1, Or.inl rfl, h0, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨h0, h1, h2⟩ := same (-1) (Int.modEq_iff_dvd.2 (by
      rw [dvd_sub_comm]; simpa using h))
    exact ⟨q, -1, Or.inl rfl, h0, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := swap 1 (by simpa using (Int.modEq_iff_dvd.2 h).symm)
    exact ⟨r, _, Or.inr hr, h0, Or.inr ⟨h1, h2⟩⟩
  · obtain ⟨r, hr, h0, h1, h2⟩ := swap (-1) (Int.modEq_iff_dvd.2 (by
      rw [dvd_sub_comm]; simpa using h))
    exact ⟨r, _, Or.inr hr, h0, Or.inr ⟨h1, h2⟩⟩

/-- A power of a `p`-th root of unity depends on the exponent modulo `p`. -/
theorem val_zpow_eq_of_modEq {t : ℂˣ} (ht : t ^ p = 1) {m n : ℤ} (h : m ≡ n [ZMOD p]) :
    (t : ℂ) ^ m = (t : ℂ) ^ n := by
  rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val]
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h
  rw [show n = m + p * c by omega, zpow_add, zpow_mul, zpow_natCast, ht, one_zpow, mul_one]

/-- The torsion identity for the pair `(b, c)` gives it for the pair `± (b, c)`. -/
theorem exists_torsion_congr {Δ : ℤ[T;T⁻¹]} {ε : ℤˣ} {j b c : ℤ}
    (h : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ b - 1) *
      ((t : ℂ) ^ c - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2)
    {s : ℤˣ} {x y : ℤ}
    (hxy : (b ≡ s * x [ZMOD p] ∧ c ≡ s * y [ZMOD p]) ∨
      (b ≡ s * y [ZMOD p] ∧ c ≡ s * x [ZMOD p])) :
    ∃ j' : ℤ, ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ x - 1) *
      ((t : ℂ) ^ y - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j' * ((t : ℂ) - 1) ^ 2 := by
  refine ⟨if s = 1 then j else j + x + y, fun t ht => ?_⟩
  have key : eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ ((s : ℤ) * x) - 1) *
      ((t : ℂ) ^ ((s : ℤ) * y) - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2 := by
    rcases hxy with ⟨hb, hc⟩ | ⟨hb, hc⟩ <;>
      rw [← val_zpow_eq_of_modEq ht hb, ← val_zpow_eq_of_modEq ht hc]
    · exact h t ht
    · rw [mul_right_comm, h t ht]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using key
  · rw [if_neg (by decide)]
    simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, zpow_neg] at key
    rw [zpow_add₀ t.ne_zero, zpow_add₀ t.ne_zero]
    have hx : (t : ℂ) ^ x ≠ 0 := zpow_ne_zero _ t.ne_zero
    have hy : (t : ℂ) ^ y ≠ 0 := zpow_ne_zero _ t.ne_zero
    field_simp at key
    linear_combination key

/-- **The torsion and Walker's `Γ` determine the polynomial**, the degree being at most half of
the period. -/
theorem eq_of_torsion (hp : 2 ≤ p) (hq : IsCoprime (p : ℤ) q) (ha : (p : ℤ) ∣ q * a ^ 2 + 1)
    {C C' : Type*} [TopologicalSpace C] [TopologicalSpace C'] {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial C Δ)
    (hΔ' : Alexander.IsNormalizedAlexanderPolynomial C' Δ')
    (hd : ∀ i, Δ.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    (hd' : ∀ i, Δ'.coeff i ≠ 0 → 2 * |i| ≤ (p : ℤ))
    {ε ε' : ℤˣ} {j j' : ℤ}
    (hA : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ * ((t : ℂ) ^ a - 1) *
      ((t : ℂ) ^ (q * a) - 1) = ((ε : ℤ) : ℂ) * (t : ℂ) ^ j * ((t : ℂ) - 1) ^ 2)
    (hA' : ∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t Δ' * ((t : ℂ) ^ a - 1) *
      ((t : ℂ) ^ (q * a) - 1) = ((ε' : ℤ) : ℂ) * (t : ℂ) ^ j' * ((t : ℂ) - 1) ^ 2)
    (hΓ : Casson.IsWalkerInvariant.gamma Δ = p * (dedekindSum q p + dedekindSum 1 p))
    (hΓ' : Casson.IsWalkerInvariant.gamma Δ' = p * (dedekindSum q p + dedekindSum 1 p)) :
    Δ = Δ' := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨l, m, t₀, u, hl, hnum, hden, hm, hma, hmq⟩ := exists_string_of_class hp hq ha
  have key : ∀ (D : ℤ[T;T⁻¹]) (_ : invert D = D)
      (_ : eval₂ (RingHom.id ℤ) 1 D = 1) (ε₀ : ℤˣ) (j₀ : ℤ),
      (∀ t : ℂˣ, t ^ p = 1 → eval₂ (Int.castRingHom ℂ) t D * ((t : ℂ) ^ a - 1) *
        ((t : ℂ) ^ (q * a) - 1) = ((ε₀ : ℤ) : ℂ) * (t : ℂ) ^ j₀ * ((t : ℂ) - 1) ^ 2) →
      Casson.IsWalkerInvariant.gamma D = p * (dedekindSum q p + dedekindSum 1 p) →
      ∀ i, (periodicTorsion D p i : ℚ) = latticeTorsion l p m t₀ i := by
    intro D hs h1 ε₀ j₀ hD hG
    have hsym := coeff_neg_of_invert_eq hs
    have hone := sum_coeff_eq_one_of_eval₂ h1
    exact eq_latticeTorsion_of_torsion hp hl hnum hm hma hmq hsym hone (by rw [hden]; exact hG) hD
  have hT : ∀ i, periodicTorsion Δ p i = periodicTorsion Δ' p i := fun i => by
    exact_mod_cast (key Δ hΔ.2.1 hΔ.2.2 ε j hA hΓ i).trans
      (key Δ' hΔ'.2.1 hΔ'.2.2 ε' j' hA' hΓ' i).symm
  refine eq_of_isNormalizedAlexanderPolynomial hΔ hΔ' hd hd' fun t ht _ => ?_
  rw [← sum_folded_mul_zpow Δ (c := fun i => (if (p : ℤ) ∣ i then 1 else 0) +
      periodicTorsion Δ p (i - 1) - 2 * periodicTorsion Δ p i + periodicTorsion Δ p (i + 1))
      (fun i => (periodicTorsion_second_difference (coeff_neg_of_invert_eq hΔ.2.1)
        (sum_coeff_eq_one_of_eval₂ hΔ.2.2) i).symm) ht,
    ← sum_folded_mul_zpow Δ' (c := fun i => (if (p : ℤ) ∣ i then 1 else 0) +
      periodicTorsion Δ' p (i - 1) - 2 * periodicTorsion Δ' p i + periodicTorsion Δ' p (i + 1))
      (fun i => (periodicTorsion_second_difference (coeff_neg_of_invert_eq hΔ'.2.1)
        (sum_coeff_eq_one_of_eval₂ hΔ'.2.2) i).symm) ht]
  simp only [hT]

end FurtherProofs.LensSpaceIntegral
