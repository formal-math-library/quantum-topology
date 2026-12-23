/-
Functions that descend along a map which is onto outside codimension two.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.Birational
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Descent of functions along a map onto a factorial variety

Let `φ : P → B` be an injective map of affine domains over an algebraically closed field of
characteristic zero, `P` factorial, and let `δ ∈ P` be such that every point of `P` with `δ ≠ 0`
is the restriction of a point of `B`, and the points of `P` that come from `B` are dense in the
zeros of `δ`.  A function of `B` that takes the same value at any two points with `δ ≠ 0` that
agree on `P` lies in `P`.

It is a fraction of elements of `P`; no prime divides the reduced denominator, as the numerator
would vanish at the zeros of this prime.

## Main results

* `FurtherTheory.dvd_of_forall_algHom`: the Nullstellensatz for the zeros of a prime element.
* `FurtherTheory.mem_range_of_forall_eq`: the descent.
-/

noncomputable section

namespace FurtherTheory

variable {k P B : Type*} [Field k] [IsAlgClosed k] [CommRing P] [Algebra k P]
  [Algebra.FiniteType k P]

/-- A function that vanishes at the zeros of a prime element is a multiple of it. -/
theorem dvd_of_forall_algHom {p : P} (hp : Prime p) {a : P}
    (h : ∀ y : P →ₐ[k] k, y p = 0 → y a = 0) : p ∣ a := by
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {p}) a) :=
    Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := k) fun f ↦
      h (f.comp (Ideal.Quotient.mkₐ k (Ideal.span {p}))) (by
        have : Ideal.Quotient.mkₐ k (Ideal.span {p}) p = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self p)
        rw [AlgHom.comp_apply, this, map_zero])
  obtain ⟨n, hn⟩ := hnil
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hn
  exact hp.dvd_of_dvd_pow hn

variable [CharZero k] [IsDomain P] [UniqueFactorizationMonoid P] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]

/-- A function on `B` whose values at the points with `δ ≠ 0` depend on their restriction to `P`
alone lies in `P`, if all points of `P` with `δ ≠ 0` are restrictions of points of `B` and the
restrictions are dense in the zeros of `δ`. -/
theorem mem_range_of_forall_eq {φ : P →ₐ[k] B} (hφ : Function.Injective φ) {δ : P} (hδ : δ ≠ 0)
    (hsurj : ∀ y : P →ₐ[k] k, y δ ≠ 0 → ∃ x : B →ₐ[k] k, x.comp φ = y)
    (hdense : ∀ a : P, (∀ x : B →ₐ[k] k, x (φ δ) = 0 → x (φ a) = 0) →
      ∀ y : P →ₐ[k] k, y δ = 0 → y a = 0)
    {F : B} (hF : ∀ x x' : B →ₐ[k] k, x.comp φ = x'.comp φ → x (φ δ) ≠ 0 → x F = x' F) :
    F ∈ φ.range := by
  obtain ⟨_, ⟨r, rfl⟩, hr0, ⟨c, hc⟩⟩ := ShortProofs.GoodLocus.exists_fraction_of_forall_eq
    φ.range (φ δ * F) fun g g' h ↦ by
      have hgg' : g.comp φ = g'.comp φ := AlgHom.ext fun x ↦ h _ ⟨x, rfl⟩
      have hδ' : g (φ δ) = g' (φ δ) := h _ ⟨δ, rfl⟩
      by_cases h0 : g (φ δ) = 0
      · rw [map_mul, map_mul, ← hδ', h0, zero_mul, zero_mul]
      · rw [map_mul, map_mul, ← hδ', hF g g' hgg' h0]
  have hb0 : r * δ ≠ 0 := mul_ne_zero (fun h ↦ hr0 (by simp [h])) hδ
  obtain ⟨a, b, e, hab, rfl, hb⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' c (r * δ) hb0
  have he0 : e ≠ 0 := fun h ↦ hb0 (by rw [← hb, h, zero_mul])
  have hb0' : b ≠ 0 := fun h ↦ hb0 (by rw [← hb, h, mul_zero])
  have hF' : φ b * F = φ a := by
    refine mul_left_cancel₀ ((map_ne_zero_iff φ hφ).2 he0) ?_
    rw [← mul_assoc, ← map_mul, hb, ← map_mul, map_mul, mul_assoc]
    exact hc.symm
  -- no prime divides the denominator
  have hunit : IsUnit b := by
    by_contra hu
    obtain ⟨p, hpi, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hu hb0'
    have hp : Prime p := hpi.prime
    refine hpi.not_isUnit (hab ?_ hpb)
    have hx : ∀ x : B →ₐ[k] k, x (φ p) = 0 → x (φ a) = 0 := fun x hx ↦ by
      obtain ⟨q, rfl⟩ := hpb
      rw [← hF', map_mul, map_mul, map_mul, hx, zero_mul, zero_mul]
    obtain ⟨n, q, hpq, rfl⟩ := WfDvdMonoid.max_power_factor' hδ hpi.not_isUnit
    refine (hp.dvd_or_dvd (dvd_of_forall_algHom (k := k) hp (a := q * a)
      fun y hy ↦ ?_)).resolve_left hpq
    by_cases hyδ : y (p ^ n * q) = 0
    · refine hdense (q * a) (fun x h ↦ ?_) y hyδ
      rw [map_mul, map_mul, map_pow, map_pow, mul_eq_zero] at h
      rw [map_mul, map_mul]
      rcases h with h | h
      · rw [hx x (eq_zero_of_pow_eq_zero h), mul_zero]
      · rw [h, zero_mul]
    · obtain ⟨x, rfl⟩ := hsurj y hyδ
      rw [map_mul, show (x.comp φ) a = 0 from hx x hy, mul_zero]
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  refine ⟨u * a, ?_⟩
  change φ (u * a) = F
  rw [map_mul, ← hF', ← mul_assoc, ← map_mul, hu, map_one, one_mul]

end FurtherTheory

end
