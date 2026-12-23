/-
Norms for an involution of a unique factorisation domain.
-/
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Norms for an involution of a unique factorisation domain

Let `R` be a unique factorisation domain with an involution `σ`.  An element `D ≠ 0` is, up to a
unit, of the form `f * σ f` as soon as its prime factorisation is symmetric under `σ` and the
primes that are associated to their own conjugates occur with even multiplicity
(`UniqueFactorizationMonoid.exists_associated_mul_map`).  The hypotheses on multiplicities follow
from two relations up to units, `D ~ σ D` and `D * h ^ 2 * a ~ σ a * g ^ 2`
(`UniqueFactorizationMonoid.exists_associated_mul_map_of_associated`); this is the form in which
the Fox–Milnor condition on the Alexander polynomial of a slice knot comes out of duality.
-/

namespace UniqueFactorizationMonoid

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- The multiplicity of a prime in a product of nonzero elements is the sum of the
multiplicities. -/
private theorem multiplicity_mul' {q a b : R} (hq : Prime q) (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity q (a * b) = multiplicity q a + multiplicity q b :=
  multiplicity_mul hq (FiniteMultiplicity.of_prime_left hq (mul_ne_zero ha hb))

omit [UniqueFactorizationMonoid R] in
/-- A prime has multiplicity zero in a prime that is not associated to it. -/
private theorem multiplicity_eq_zero_of_not_associated {q p : R} (hq : Prime q) (hp : Prime p)
    (h : ¬ Associated q p) : multiplicity q p = 0 :=
  multiplicity_eq_zero.mpr fun hdvd => h (hq.associated_of_dvd hp hdvd)

variable (σ : R ≃+* R)

omit [IsDomain R] [UniqueFactorizationMonoid R] in
/-- Conjugating both arguments by an involution does not change a multiplicity; here the first
argument is conjugated, and the second one is written as a conjugate. -/
private theorem multiplicity_map_left (hσ : ∀ x, σ (σ x) = x) (q x : R) :
    multiplicity (σ q) x = multiplicity q (σ x) := by
  conv_lhs => rw [← hσ x]
  exact multiplicity_map_eq σ

/-- **Norms for an involution.**  Let `σ` be an involution of a unique factorisation domain and
`D` a nonzero element.  Suppose that every prime that is associated to its conjugate has even
multiplicity in `D`, and that every prime has the same multiplicity in `D` as its conjugate.
Then `D` is associated to `f * σ f` for some `f`. -/
theorem exists_associated_mul_map (hσ : ∀ x, σ (σ x) = x) :
    ∀ D : R, D ≠ 0 →
      (∀ p : R, Prime p → Associated p (σ p) → Even (multiplicity p D)) →
      (∀ p : R, Prime p → multiplicity (σ p) D = multiplicity p D) →
      ∃ f : R, Associated D (f * σ f) := by
  intro D
  induction D using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ D ih =>
  intro hD heven hsymm
  by_cases hu : IsUnit D
  · exact ⟨1, by simpa using associated_one_iff_isUnit.mpr hu⟩
  obtain ⟨p, hpirr, hpD⟩ := WfDvdMonoid.exists_irreducible_factor hu hD
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  have hσp : Prime (σ p) := (MulEquiv.prime_iff σ).mpr hp
  by_cases hpσ : Associated p (σ p)
  · -- a self-conjugate prime divides `D` at least twice
    have h2 : 2 ≤ multiplicity p D := by
      have h1 : 0 < multiplicity p D := multiplicity_pos_of_dvd hpD
      obtain ⟨r, hr⟩ := heven p hp hpσ
      omega
    obtain ⟨D₁, hD₁⟩ := pow_dvd_of_le_multiplicity h2
    have hD₁0 : D₁ ≠ 0 := by
      rintro rfl
      exact hD (by simpa using hD₁)
    have hpp : p * p ≠ 0 := mul_ne_zero hp.ne_zero hp.ne_zero
    have hD₁' : D = p * p * D₁ := by rw [hD₁]; ring
    have hmul : ∀ q : R, Prime q →
        multiplicity q D = 2 * multiplicity q p + multiplicity q D₁ := by
      intro q hq
      rw [hD₁', multiplicity_mul' hq hpp hD₁0, multiplicity_mul' hq hp.ne_zero hp.ne_zero]
      ring
    have hlt : DvdNotUnit D₁ D := by
      refine ⟨hD₁0, p * p, fun h => hp.not_isUnit (isUnit_of_mul_isUnit_left h), ?_⟩
      rw [hD₁']; ring
    obtain ⟨f, hf⟩ := ih D₁ hlt hD₁0
      (fun q hq hqσ => by
        have h := heven q hq hqσ
        rw [hmul q hq] at h
        exact (Nat.even_add.mp h).mp (even_two_mul _))
      (fun q hq => by
        have h1 := hmul q hq
        have h2 := hmul (σ q) ((MulEquiv.prime_iff σ).mpr hq)
        have h3 : multiplicity (σ q) p = multiplicity q p := by
          rw [multiplicity_map_left σ hσ]
          exact multiplicity_eq_of_associated_right hpσ.symm
        have h4 := hsymm q hq
        omega)
    refine ⟨p * f, ?_⟩
    have h1 : Associated (p * p * D₁) (p * σ p * (f * σ f)) :=
      (hpσ.mul_left p).mul_mul hf
    rw [hD₁', map_mul]
    convert h1 using 1
    ring
  · -- a prime not associated to its conjugate divides `D` together with its conjugate
    have hσpD : σ p ∣ D := by
      apply dvd_of_multiplicity_pos
      rw [hsymm p hp]
      exact multiplicity_pos_of_dvd hpD
    obtain ⟨c, hc⟩ := hσpD
    have hpc : p ∣ c := by
      have h : p ∣ σ p * c := hc ▸ hpD
      exact (hp.dvd_or_dvd h).resolve_left fun h' => hpσ (hp.associated_of_dvd hσp h')
    obtain ⟨D₁, rfl⟩ := hpc
    have hD₁' : D = p * σ p * D₁ := by rw [hc]; ring
    have hD₁0 : D₁ ≠ 0 := by
      rintro rfl
      exact hD (by simpa using hD₁')
    have hpp : p * σ p ≠ 0 := mul_ne_zero hp.ne_zero hσp.ne_zero
    have hmul : ∀ q : R, Prime q →
        multiplicity q D = multiplicity q p + multiplicity q (σ p) + multiplicity q D₁ := by
      intro q hq
      rw [hD₁', multiplicity_mul' hq hpp hD₁0, multiplicity_mul' hq hp.ne_zero hσp.ne_zero]
    have hlt : DvdNotUnit D₁ D := by
      refine ⟨hD₁0, p * σ p, fun h => hp.not_isUnit (isUnit_of_mul_isUnit_left h), ?_⟩
      rw [hD₁']; ring
    obtain ⟨f, hf⟩ := ih D₁ hlt hD₁0
      (fun q hq hqσ => by
        have h := heven q hq hqσ
        have h1 : multiplicity q p = 0 :=
          multiplicity_eq_zero_of_not_associated hq hp fun hqp =>
            hpσ ((hqp.symm.trans hqσ).trans (hqp.map σ))
        have h2 : multiplicity q (σ p) = 0 :=
          multiplicity_eq_zero_of_not_associated hq hσp fun hqp => by
            have h3 : Associated (σ q) p := by simpa [hσ] using hqp.map σ
            exact hpσ ((h3.symm.trans hqσ.symm).trans hqp)
        rw [hmul q hq, h1, h2, zero_add, zero_add] at h
        exact h)
      (fun q hq => by
        have h1 := hmul q hq
        have h2 := hmul (σ q) ((MulEquiv.prime_iff σ).mpr hq)
        have h3 : multiplicity (σ q) p = multiplicity q (σ p) := multiplicity_map_left σ hσ q p
        have h4 : multiplicity (σ q) (σ p) = multiplicity q p := multiplicity_map_eq σ
        have h5 := hsymm q hq
        omega)
    refine ⟨p * f, ?_⟩
    have h1 : Associated (p * σ p * D₁) (p * σ p * (f * σ f)) := hf.mul_left _
    rw [hD₁', map_mul]
    convert h1 using 1
    ring

/-- **Norms for an involution, from relations up to units.**  Let `σ` be an involution of a
unique factorisation domain and let `D`, `a`, `g`, `h` be nonzero.  If `D` is associated to its
conjugate and `D * h ^ 2 * a` is associated to `σ a * g ^ 2`, then `D` is associated to `f * σ f`
for some `f`. -/
theorem exists_associated_mul_map_of_associated (hσ : ∀ x, σ (σ x) = x) {D a g h : R}
    (hD : D ≠ 0) (ha : a ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0) (hsymm : Associated D (σ D))
    (hrel : Associated (D * (h * h) * a) (σ a * (g * g))) :
    ∃ f : R, Associated D (f * σ f) := by
  have hσa : σ a ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr ha
  refine exists_associated_mul_map σ hσ D hD ?_ ?_
  · intro p hp hpσ
    have h1 : multiplicity p (D * (h * h) * a) = multiplicity p (σ a * (g * g)) :=
      multiplicity_eq_of_associated_right hrel
    rw [multiplicity_mul' hp (mul_ne_zero hD (mul_ne_zero hh hh)) ha,
      multiplicity_mul' hp hD (mul_ne_zero hh hh), multiplicity_mul' hp hh hh,
      multiplicity_mul' hp hσa (mul_ne_zero hg hg), multiplicity_mul' hp hg hg] at h1
    have h2 : multiplicity p (σ a) = multiplicity p a := by
      rw [← multiplicity_map_left σ hσ]
      exact multiplicity_eq_of_associated_left hpσ
    exact ⟨multiplicity p g - multiplicity p h, by omega⟩
  · intro p hp
    rw [multiplicity_map_left σ hσ]
    exact multiplicity_eq_of_associated_right hsymm.symm

end UniqueFactorizationMonoid
