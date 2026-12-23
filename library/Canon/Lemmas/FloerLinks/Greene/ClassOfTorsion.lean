/-
The class of a lens space surgery from the torsion coefficients of the knot.
-/
import Canon.Lemmas.FloerLinks.Greene.FoldedPolynomial
import Canon.Lemmas.FloerLinks.Greene.LatticeClass
import Canon.Lemmas.FloerLinks.Greene.TorsionCoefficients
import Canon.Lemmas.NumberTheory.DedekindInverse

/-!
# The class from torsion coefficients

For `q a ^ 2 ≡ -1` modulo `p` the string of `p / (q mod p)` and the step `-q a`, inverse to `a`,
identify the periodised torsion coefficients of a knot with those of the linear lattice as soon
as the knot has the torsion of `L(p, q)` at the roots of unity and Walker's `Γ` of that surgery.
So the coefficients vanish somewhere, the degree is at most `p / 2` and `a` is, up to sign and
inversion, a parameter of the Berge list.

## Main results

* `FloerLinks.Greene.eq_latticeTorsion_of_torsion`: the identification.
* `FloerLinks.Greene.exists_isBergeParameter_and_degree_le`: the class and the degree.
-/

open LaurentPolynomial
open scoped LaurentPolynomial

namespace FloerLinks.Greene

open Finset _root_.Greene

variable {p : ℕ}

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

end FloerLinks.Greene
