import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

/-!
# Localisation at the prime divisors of an element

If all elements without common prime divisor with `a` are inverted in a factorial domain, then the
prime divisors of `a` are the only primes, and the ring is a principal ideal domain.
-/

namespace HandleCalculus.Gompf

variable {S : Type*} [CommRing S] [IsDomain S]

/-- The elements that have no prime divisor in common with `a`. -/
def coprimeSubmonoid (a : S) : Submonoid S where
  carrier := {s | s ≠ 0 ∧ ∀ p, Prime p → p ∣ a → ¬ p ∣ s}
  one_mem' := ⟨one_ne_zero, fun _ hp _ h ↦ hp.not_isUnit (isUnit_of_dvd_one h)⟩
  mul_mem' h h' := ⟨mul_ne_zero h.1 h'.1, fun p hp hpa hps ↦
    (hp.dvd_or_dvd hps).elim (h.2 p hp hpa) (h'.2 p hp hpa)⟩

/-- An automorphism that fixes `a` preserves these elements. -/
theorem map_coprimeSubmonoid {a : S} {e : S ≃+* S} (he : e a = a) :
    (coprimeSubmonoid a).map e.toMonoidHom = coprimeSubmonoid a := by
  have h : ∀ (e : S ≃+* S) (s : S), e a = a → s ∈ coprimeSubmonoid a → e s ∈ coprimeSubmonoid a :=
    fun e s he hs ↦ ⟨(map_ne_zero_iff e e.injective).2 hs.1, fun p hp hpa hps ↦
      hs.2 (e.symm p) ((MulEquiv.prime_iff e.symm).2 hp)
        (by rw [← e.symm_apply_apply a, he]; exact map_dvd e.symm hpa)
        (by rw [← e.symm_apply_apply s]; exact map_dvd e.symm hps)⟩
  ext s
  refine ⟨?_, fun hs ↦ ⟨e.symm s, h e.symm s (e.symm_apply_eq.2 he.symm) hs, e.apply_symm_apply s⟩⟩
  rintro ⟨s, hs, rfl⟩
  exact h e s he hs

variable {a : S} {R : Type*} [CommRing R] [Algebra S R] [IsLocalization (coprimeSubmonoid a) R]

/-- Every element of the localisation that is not a unit is divisible by a prime divisor of `a`. -/
theorem exists_prime_algebraMap_dvd {r : R} (hr : ¬ IsUnit r) (hr0 : r ≠ 0) :
    ∃ p, Prime p ∧ p ∣ a ∧ algebraMap S R p ∣ r := by
  obtain ⟨⟨s, m⟩, h⟩ := IsLocalization.surj (coprimeSubmonoid a) r
  have hm := IsLocalization.map_units R m
  have hs : s ∉ coprimeSubmonoid a := fun hs ↦ hr
    (isUnit_of_mul_isUnit_left (h ▸ IsLocalization.map_units R (⟨s, hs⟩ : coprimeSubmonoid a)))
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hr0 (hm.mul_left_eq_zero.1 (h.trans (map_zero _)))
  obtain ⟨p, hp, hpa, hps⟩ : ∃ p, Prime p ∧ p ∣ a ∧ p ∣ s := by
    by_contra! h
    exact hs ⟨hs0, h⟩
  exact ⟨p, hp, hpa, hm.dvd_mul_right.1 (h ▸ map_dvd _ hps)⟩

/-- These elements are not zero divisors. -/
theorem coprimeSubmonoid_le_nonZeroDivisors (a : S) : coprimeSubmonoid a ≤ nonZeroDivisors S :=
  le_nonZeroDivisors_of_noZeroDivisors fun h ↦ h.1 rfl

/-- The prime divisors of `a` are prime elements of the localisation. -/
theorem prime_algebraMap {p : S} (hp : Prime p) (hpa : p ∣ a) : Prime (algebraMap S R p) := by
  let f := IsLocalization.toLocalizationMap (coprimeSubmonoid a) R
  refine f.map_prime hp ((map_ne_zero_iff _ (IsLocalization.injective R
    (coprimeSubmonoid_le_nonZeroDivisors a))).2 hp.ne_zero) fun h ↦ ?_
  obtain ⟨m, hm, hpm⟩ := f.map_isUnit_iff.1 h
  exact hm.2 p hp hpa hpm

variable [UniqueFactorizationMonoid S]

/-- An element divides another one if it does so in the localisation, and all its prime divisors are
prime divisors of `a`. -/
theorem dvd_of_algebraMap_dvd {s s' : S} (hs0 : s ≠ 0) (hs : ∀ p, Prime p → p ∣ s → p ∣ a)
    (h : algebraMap S R s ∣ algebraMap S R s') : s ∣ s' := by
  obtain ⟨m, hm, hms⟩ :=
    (IsLocalization.toLocalizationMap (coprimeSubmonoid a) R).map_dvd_map.1 h
  exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hs0
    (fun hps hpm hp ↦ hm.2 _ hp (hs _ hp hps) hpm) hms

/-- **Theorem.** The localisation at the prime divisors of `a` is a principal ideal domain. -/
theorem isPrincipalIdealRing_of_isLocalization [IsDomain R] (ha : a ≠ 0) :
    IsPrincipalIdealRing R := by
  classical
  have := UniqueFactorizationMonoid.of_isLocalization (coprimeSubmonoid a) R
  refine .of_prime_ne_bot fun P hP hP0 ↦ ?_
  let s := (UniqueFactorizationMonoid.factors a).toFinset
  have hprime : ∀ q ∈ s, Prime (algebraMap S R q) := fun q hq ↦ prime_algebraMap (a := a)
    (UniqueFactorizationMonoid.prime_of_factor q (Multiset.mem_toFinset.1 hq))
    (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.1 hq))
  have h1 : ∀ r ∈ P, r ≠ 0 → ∃ q ∈ s, r ∈ Ideal.span {algebraMap S R q} := fun r hr hr0 ↦ by
    obtain ⟨p, hp, hpa, hpr⟩ := exists_prime_algebraMap_dvd (a := a)
      (fun h ↦ hP.ne_top (Ideal.eq_top_of_isUnit_mem P hr h)) hr0
    obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd ha hp.irreducible hpa
    exact ⟨q, Multiset.mem_toFinset.2 hq, Ideal.mem_span_singleton.2
      ((hpq.map (algebraMap S R)).symm.dvd.trans hpr)⟩
  obtain ⟨r, hr, hrp⟩ := hP.exists_mem_prime_of_ne_bot hP0
  obtain ⟨q, hq, hPq⟩ := (Ideal.subset_union_prime (s := s)
    (f := fun q ↦ Ideal.span {algebraMap S R q}) 0 0 fun q hq _ _ ↦
      (Ideal.span_singleton_prime (hprime q hq).ne_zero).2 (hprime q hq)).1 fun x hx ↦ by
        obtain rfl | hx0 := eq_or_ne x 0
        · obtain ⟨q, hq, -⟩ := h1 r hr hrp.ne_zero
          exact Set.mem_biUnion hq (Ideal.zero_mem _)
        · obtain ⟨q, hq, hxq⟩ := h1 x hx hx0
          exact Set.mem_biUnion hq hxq
  refine ⟨algebraMap S R q, le_antisymm hPq ?_⟩
  rw [Ideal.submodule_span_eq, Ideal.span_singleton_le_iff_mem]
  exact P.mem_of_dvd ((hprime q hq).associated_of_dvd hrp
    (Ideal.mem_span_singleton.1 (hPq hr))).symm.dvd hr

end HandleCalculus.Gompf
