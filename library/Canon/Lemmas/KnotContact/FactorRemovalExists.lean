/-
Existence and uniqueness of polynomials freed from their trivial factors.
-/
import Canon.KnotContact.FactorRemoval
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Removal of trivial factors: existence and uniqueness

* `KnotContact.exists_isNontrivialPart`: the square-free part of a non-zero element without the
  discarded factors exists; any two are associated, `KnotContact.IsNontrivialPart.associated`.
* `KnotContact.exists_isPartInvolvingVariable`, `KnotContact.IsPartInvolvingVariable.associated`:
  the same for the part of a polynomial that involves its variable.
-/

namespace KnotContact

open UniqueFactorizationMonoid

section

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R] {keep : R → Prop}
  {a b b' : R}

/-- The part exists, for a class of factors closed under units. -/
theorem exists_isNontrivialPart (hkeep : ∀ p q : R, Associated p q → keep p → keep q)
    (ha : a ≠ 0) : ∃ b, IsNontrivialPart keep a b := by
  classical
  induction a using induction_on_prime with
  | h₁ => exact absurd rfl ha
  | h₂ x hx =>
    exact ⟨1, squarefree_one, fun p hp => ⟨fun h => absurd (isUnit_of_dvd_one h) hp.not_isUnit,
      fun h => absurd (isUnit_of_dvd_unit h.1 hx) hp.not_isUnit⟩⟩
  | h₃ x p hx hp ih =>
    obtain ⟨b, hb, hd⟩ := ih hx
    have key {q : R} (hq : Irreducible q) : q ∣ p * x ↔ Associated q p ∨ q ∣ x :=
      ⟨fun h => (hq.prime.dvd_or_dvd h).imp_left fun h =>
        (hq.associated_of_dvd hp.irreducible h), fun h => h.elim
          (fun h => h.dvd.mul_right x) fun h => h.mul_left p⟩
    by_cases hk : keep p ∧ ¬ p ∣ x
    · refine ⟨p * b, ?_, fun q hq => ?_⟩
      · refine (squarefree_mul_iff).2 ⟨?_, hp.irreducible.squarefree, hb⟩
        exact (hp.irreducible.isRelPrime_iff_not_dvd).2 fun h => hk.2 ((hd p hp.irreducible).1 h).1
      · rw [key hq]
        constructor
        · intro h
          rcases hq.prime.dvd_or_dvd h with h | h
          · have hqp := hq.associated_of_dvd hp.irreducible h
            exact ⟨.inl hqp, hkeep _ _ hqp.symm hk.1⟩
          · exact ⟨.inr ((hd q hq).1 h).1, ((hd q hq).1 h).2⟩
        · rintro ⟨h | h, hk'⟩
          · exact h.dvd.mul_right b
          · exact ((hd q hq).2 ⟨h, hk'⟩).mul_left p
    · refine ⟨b, hb, fun q hq => ?_⟩
      rw [hd q hq, key hq]
      refine ⟨fun h => ⟨.inr h.1, h.2⟩, ?_⟩
      rintro ⟨h | h, hk'⟩
      · exact ⟨h.dvd.trans (not_not.1 fun hx => hk ⟨hkeep _ _ h hk', hx⟩), hk'⟩
      · exact ⟨h, hk'⟩

end

open Polynomial

variable {R : Type*} [CommRing R] [UniqueFactorizationMonoid R] {a b b' : R[X]}

variable (a) in
/-- The part of a polynomial that involves its variable exists. -/
theorem exists_isPartInvolvingVariable : ∃ b, IsPartInvolvingVariable a b :=
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  let _ := toStrongNormalizedGCDMonoid R
  ⟨a.primPart, isPrimitive_primPart a, a.content, eq_C_content_mul_primPart a⟩

/-- It is unique up to a unit. -/
theorem IsPartInvolvingVariable.associated (ha : a ≠ 0) (h : IsPartInvolvingVariable a b)
    (h' : IsPartInvolvingVariable a b') : Associated b b' := by
  let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := R)
  let _ := toStrongNormalizedGCDMonoid R
  have key {b : R[X]} (h : IsPartInvolvingVariable a b) : Associated a.primPart b := by
    obtain ⟨hb, c, rfl⟩ := h
    rw [primPart_mul ha, hb.primPart_eq]
    exact associated_unit_mul_left b _ (isUnit_primPart_C c)
  exact (key h).symm.trans (key h')

end KnotContact
