import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.BranchRings
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# The components at a point with two branches

The functions that vanish on a branch are a minimal prime of the local ring, and there are no other
minimal primes. If the two branches lie on different components, each component is smooth at the
point, and a function that vanishes at the point on one component extends by zero to the other.

## Main results

* `FurtherNotions.StableMap.IsBranches.minimalPrimes_eq`
* `FurtherNotions.StableMap.IsBranches.ker_eq_bot`
* `FurtherNotions.StableMap.IsBranches.exists_sub_mem_ker`
* `FurtherNotions.StableMap.IsBranches.isDiscreteValuationRing_quotient`
-/

open IsLocalRing

namespace FurtherNotions.StableMap.IsBranches

variable {R : Type*} [CommRing R] [IsLocalRing R] {V : Fin 2 → Type*} [∀ i, CommRing (V i)]
  [∀ i, IsDomain (V i)] [∀ i, IsDiscreteValuationRing (V i)] {r : ∀ i, R →+* V i}
  (h : IsBranches r)

include h

/-- A function that vanishes on both branches is zero. -/
theorem eq_zero {a : R} (ha : ∀ i, r i a = 0) : a = 0 :=
  zero_dvd_iff.1 (h.dvd (s := 0) (c := 0) (b := 0) (by simp [ha]) (by simp))

/-- If the functions that vanish on one branch vanish on the other, there are none but zero. -/
theorem ker_eq_bot_of_le {i : Fin 2} (hi : RingHom.ker (r i) ≤ RingHom.ker (r (1 - i)))
    (j : Fin 2) : RingHom.ker (r j) = ⊥ := by
  have h0 : Function.Injective (r i) := (injective_iff_map_eq_zero _).2 fun a ha => h.eq_zero
    fun k => by
      obtain rfl | rfl : k = i ∨ k = 1 - i := by omega
      exacts [ha, hi ha]
  have : IsDomain R := h0.isDomain
  refine (Submodule.eq_bot_iff _).2 fun s hs => by_contra fun hs0 => ?_
  exact h.map_ne_zero j (mem_nonZeroDivisors_of_ne_zero hs0) hs

/-- If the same functions vanish on both branches, there are none but zero. -/
theorem ker_eq_bot (he : RingHom.ker (r 0) = RingHom.ker (r 1)) (i : Fin 2) :
    RingHom.ker (r i) = ⊥ :=
  h.ker_eq_bot_of_le (i := 0) he.le i

/-- **The components at a point are those of its branches.** -/
theorem minimalPrimes_eq : minimalPrimes R = Set.range fun i => RingHom.ker (r i) := by
  have hle {p : Ideal R} (hp : p.IsPrime) : ∃ i, RingHom.ker (r i) ≤ p := by
    have h0 : RingHom.ker (r 0) ⊓ RingHom.ker (r 1) ≤ p := fun a ha => by
      rw [h.eq_zero (Fin.forall_fin_two.2 ha)]
      exact zero_mem p
    exact (hp.inf_le.1 h0).elim (⟨0, ·⟩) (⟨1, ·⟩)
  ext p
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hle hp.1.1
    exact ⟨i, hi.antisymm (hp.2 ⟨RingHom.ker_isPrime _, bot_le⟩ hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨RingHom.ker_isPrime _, bot_le⟩, fun q hq hqi => ?_⟩
    obtain ⟨k, hk⟩ := hle hq.1
    obtain rfl | rfl : k = i ∨ i = 1 - k := by omega
    · exact hk
    · exact (h.ker_eq_bot_of_le (hk.trans hqi) _).le.trans bot_le

variable (hne : RingHom.ker (r 0) ≠ RingHom.ker (r 1))

include hne

/-- On one of two components there is a function that vanishes on the other. -/
theorem exists_map_ne_zero (i : Fin 2) : ∃ s, r i s ≠ 0 ∧ r (1 - i) s = 0 := by
  by_contra! hs
  have h0 : RingHom.ker (r (1 - i)) ≤ RingHom.ker (r (1 - (1 - i))) := by
    rw [show 1 - (1 - i) = i by omega]
    exact fun s h0 => by_contra fun h1 => hs s h1 h0
  exact hne ((h.ker_eq_bot_of_le h0 0).trans (h.ker_eq_bot_of_le h0 1).symm)

/-- A quotient of functions on one of two components that has a value at the point is a function,
which can be continued to the other component by any function with that value. -/
theorem exists_map_eq (i : Fin 2) {a s : R} {b : V i} (hs : r i s ≠ 0) (hb : r i a = r i s * b)
    {c : R} (hc : b - r i c ∈ maximalIdeal (V i)) : ∃ e, r i e = b ∧ r (1 - i) e = r (1 - i) c := by
  obtain ⟨u, hu, hu'⟩ := h.exists_map_ne_zero hne i
  obtain ⟨t, ht, ht'⟩ := h.exists_map_ne_zero hne (1 - i)
  rw [show 1 - (1 - i) = i by omega] at ht'
  have key (k : Fin 2) : ∃ b', r k (a * u + c * t) = r k (s * u + t) * b' ∧
      b' - r k c ∈ maximalIdeal (V k) := by
    obtain rfl | rfl : k = i ∨ k = 1 - i := by omega
    · exact ⟨b, by simp [ht', hb, mul_right_comm], hc⟩
    · exact ⟨r _ c, by simp [hu', mul_comm], by simp⟩
  choose b' hb' hc' using key
  obtain ⟨e, he⟩ := h.dvd hb' hc'
  refine ⟨e, ?_, ?_⟩
  · have := congrArg (r i) he
    simp only [map_add, map_mul, ht', hb, mul_zero, add_zero] at this
    exact mul_left_cancel₀ (mul_ne_zero hs hu) (by linear_combination -this)
  · have := congrArg (r (1 - i)) he
    simp only [map_add, map_mul, hu', mul_zero, zero_add] at this
    exact mul_left_cancel₀ ht (this.symm.trans (mul_comm _ _))

/-- **Extension by zero**: a function that vanishes at the point can be changed away from one
component so that it vanishes on the other. -/
theorem exists_sub_mem_ker (i : Fin 2) {a : R} (ha : a ∈ maximalIdeal R) :
    ∃ b, b - a ∈ RingHom.ker (r i) ∧ ∀ j ≠ i, b ∈ RingHom.ker (r j) := by
  obtain ⟨e, he, he'⟩ := h.exists_map_eq hne i (a := a) (s := 1) (b := r i a) (c := 0) (by simp)
    (by simp) (by
      rw [map_zero, sub_zero, ← h.map_maximalIdeal i]
      exact Ideal.mem_map_of_mem _ ha)
  refine ⟨e, by rw [RingHom.mem_ker, map_sub, he, sub_self], fun j hj => ?_⟩
  obtain rfl : j = 1 - i := by omega
  exact he'.trans (map_zero _)

/-- **Each of two components is smooth at the point.** -/
theorem isDiscreteValuationRing_quotient [IsNoetherianRing R] (i : Fin 2) :
    ∃ _ : IsDomain (R ⧸ RingHom.ker (r i)), IsDiscreteValuationRing (R ⧸ RingHom.ker (r i)) := by
  have := RingHom.ker_isPrime (r i)
  have hd : IsDomain (R ⧸ RingHom.ker (r i)) := inferInstance
  have : IsLocalRing (R ⧸ RingHom.ker (r i)) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have key {a s : R} (hs : r i s ∣ r i a) :
      Ideal.Quotient.mk (RingHom.ker (r i)) s ∣ Ideal.Quotient.mk (RingHom.ker (r i)) a := by
    obtain ⟨b, hb⟩ := hs
    by_cases hs : r i s = 0
    · have ha : a ∈ RingHom.ker (r i) := by rw [RingHom.mem_ker, hb, hs, zero_mul]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 ha).symm ▸ dvd_zero (Ideal.Quotient.mk _ s)
    · obtain ⟨c, hc⟩ := h.exists_sub_mem i b
      obtain ⟨e, rfl, -⟩ := h.exists_map_eq hne i hs hb hc
      refine ⟨Ideal.Quotient.mk _ e, ?_⟩
      rw [← map_mul, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, map_mul, hb, sub_self]
  refine ⟨hd, ((IsDiscreteValuationRing.TFAE _ fun hf => ?_).out 0 1).2
    (ValuationRing.iff_dvd_total.2 ⟨fun x y => ?_⟩)⟩
  · refine IsDiscreteValuationRing.not_a_field (V i) (eq_bot_iff.2 ?_)
    rw [← h.map_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (RingHom.ker (r i))) ha
    rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
      isField_iff_maximalIdeal_eq.1 hf] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (ValuationRing.dvd_total (r i a) (r i s)).imp key key

end FurtherNotions.StableMap.IsBranches
