/-
The fractions with denominators prime to one prime element.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Fractions with denominators prime to a prime

For an injective map of a domain into a field and a prime `π` of the domain the quotients whose
denominators are not divisible by `π` form a local ring; it is a discrete valuation ring when the
domain has factorisation.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Assembly

variable {B K : Type*} [CommRing B] [Field K] (ι : B →+* K) {π : B} (hπ : Prime π)

/-- The quotients with denominators not divisible by `π`. -/
def primeFractions : Subring K where
  carrier := {x | ∃ p d : B, ¬π ∣ d ∧ x * ι d = ι p}
  zero_mem' := ⟨0, 1, hπ.not_dvd_one, by simp⟩
  one_mem' := ⟨1, 1, hπ.not_dvd_one, by simp⟩
  add_mem' := by
    rintro x y ⟨p, d, hd, hx⟩ ⟨p', d', hd', hy⟩
    refine ⟨p * d' + p' * d, d * d', fun h => (hπ.dvd_or_dvd h).elim hd hd', ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨p, d, hd, hx⟩ ⟨p', d', hd', hy⟩
    refine ⟨p * p', d * d', fun h => (hπ.dvd_or_dvd h).elim hd hd', ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨p, d, hd, hx⟩
    exact ⟨-p, d, hd, by rw [map_neg, ← hx, neg_mul]⟩

/-- The elements of the domain belong to the ring. -/
theorem map_mem (b : B) : ι b ∈ primeFractions ι hπ :=
  ⟨b, 1, hπ.not_dvd_one, by simp⟩

variable {ι}

/-- An element with a numerator prime to `π` has its inverse in the ring. -/
theorem inv_mem (hι : Function.Injective ι) {x : K} {p d : B} (hp : ¬π ∣ p)
    (hx : x * ι d = ι p) : x⁻¹ ∈ primeFractions ι hπ := by
  refine ⟨d, p, hp, ?_⟩
  have hp0 : ι p ≠ 0 := (map_ne_zero_iff _ hι).2 fun h => hp (h ▸ dvd_zero π)
  have hx0 : x ≠ 0 := fun h => hp0 (by rw [← hx, h, zero_mul])
  rw [← hx, inv_mul_cancel_left₀ hx0]

/-- The inverse of an element of the domain prime to `π`. -/
theorem inv_map_mem (hι : Function.Injective ι) {b : B} (hb : ¬π ∣ b) :
    (ι b)⁻¹ ∈ primeFractions ι hπ :=
  inv_mem hπ hι (d := 1) hb (by simp)

/-- The units of the ring among the elements of the domain. -/
theorem isUnit_map_iff (hι : Function.Injective ι) {b : B} :
    IsUnit (⟨ι b, map_mem ι hπ b⟩ : primeFractions ι hπ) ↔ ¬π ∣ b := by
  constructor
  · intro h hb
    obtain ⟨⟨y, p, d, hd, hy⟩, hyb⟩ := isUnit_iff_exists_inv'.1 h
    have h1 : y * ι b = 1 := congrArg Subtype.val hyb
    have h2 : ι (b * p) = ι d := by rw [map_mul, ← hy, ← mul_assoc, mul_comm (ι b), h1, one_mul]
    exact hd (hι h2 ▸ hb.mul_right p)
  · intro hb
    exact IsUnit.of_mul_eq_one ⟨_, inv_map_mem hπ hι hb⟩
      (Subtype.ext (mul_inv_cancel₀ ((map_ne_zero_iff _ hι).2 fun h => hb (h ▸ dvd_zero π))))

variable [IsDomain B]

/-- The ring is a discrete valuation ring. -/
theorem isDiscreteValuationRing_primeFractions [WfDvdMonoid B] (hι : Function.Injective ι) :
    IsDiscreteValuationRing (primeFractions ι hπ) := by
  let ϖ : primeFractions ι hπ := ⟨ι π, map_mem ι hπ π⟩
  have hϖ : ¬IsUnit ϖ := fun h => (isUnit_map_iff hπ hι).1 h dvd_rfl
  have key : ∀ x : primeFractions ι hπ, x ≠ 0 → ∃ n : ℕ, Associated (ϖ ^ n) x := by
    rintro ⟨x, p, d, hd, hx⟩ hx0
    have hp : p ≠ 0 := fun h => by
      rw [h, map_zero, mul_eq_zero] at hx
      exact hx.elim (fun e => hx0 (Subtype.ext e))
        ((map_ne_zero_iff _ hι).2 fun e => hd (e ▸ dvd_zero π))
    obtain ⟨n, c, hc, rfl⟩ := WfDvdMonoid.max_power_factor hp hπ.irreducible
    have hu := (isUnit_map_iff hπ hι).2 hc
    have hv := (isUnit_map_iff hπ hι).2 hd
    refine ⟨n, (hu.unit * hv.unit⁻¹), ?_⟩
    rw [Units.val_mul, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec,
      IsUnit.unit_spec]
    exact Subtype.ext (by simpa [ϖ, map_mul, map_pow] using hx.symm)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨ϖ, ⟨hϖ, fun a b hab => ?_⟩, fun {x} hx => key x hx⟩
  have hϖ0 : ϖ ≠ 0 := fun h => hπ.ne_zero (hι (by simpa [ϖ] using congrArg Subtype.val h))
  obtain ⟨i, hi⟩ := key a (left_ne_zero_of_mul (hab ▸ hϖ0))
  obtain ⟨j, hj⟩ := key b (right_ne_zero_of_mul (hab ▸ hϖ0))
  rcases i with _ | i
  · exact Or.inl (hi.isUnit (by simp))
  rcases j with _ | j
  · exact Or.inr (hj.isUnit (by simp))
  refine absurd ?_ hϖ
  have h : Associated (ϖ * 1) (ϖ * (ϖ ^ (i + j + 1))) := by
    rw [mul_one, ← pow_succ', show i + j + 1 + 1 = (i + 1) + (j + 1) by omega, pow_add]
    exact (hab ▸ (hi.mul_mul hj).symm)
  have := (h.of_mul_left (Associated.refl ϖ) hϖ0).symm.isUnit_iff.2 isUnit_one
  exact isUnit_pow_succ_iff.1 this

end LMOV.Assembly
