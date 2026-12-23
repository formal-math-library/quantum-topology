/-
A group in which torsion elements of two given prime orders lie in no common cyclic subgroup.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith

/-!
# Two torsion elements without a common cyclic subgroup

For primes `a`, `b` there are a group and elements `g`, `h` of orders `a`, `b` no conjugates of
whose nontrivial powers lie in one cyclic subgroup: for distinct primes the permutations of
`a + b - 1` points, which have no element of order `a * b`, and for equal ones the plane over the
field with `a` elements.

## Main results

* `Group.exists_pair_not_mem_zpowers`: the group and the elements.
-/

open Equiv

namespace Group

/-- A permutation of fewer than `a + b` points has no order divisible by both distinct primes
`a` and `b`. -/
theorem not_mul_dvd_orderOf_perm {α : Type*} [Fintype α] [DecidableEq α] {a b : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (hn : Fintype.card α < a + b) (σ : Perm α) :
    ¬ a * b ∣ orderOf σ := by
  intro h
  have key : ∀ {c : ℕ}, c.Prime → c ∣ a * b → ∃ m ∈ σ.cycleType, c ∣ m := fun {c} hc hcd => by
    have hl : c ∣ σ.cycleType.lcm := σ.lcm_cycleType ▸ hcd.trans h
    clear h
    generalize σ.cycleType = s at hl ⊢
    induction s using Multiset.induction_on with
    | empty => simp [hc.ne_one] at hl
    | cons m t ih =>
      rw [Multiset.lcm_cons] at hl
      rcases (Nat.Prime.dvd_mul hc).1
        (hl.trans (lcm_dvd_iff.2 ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩)) with h | h
      · exact ⟨m, Multiset.mem_cons_self m t, h⟩
      · obtain ⟨k, hk, hk'⟩ := ih h
        exact ⟨k, Multiset.mem_cons_of_mem hk, hk'⟩
  obtain ⟨m, hm, hma⟩ := key ha (dvd_mul_right a b)
  obtain ⟨k, hk, hkb⟩ := key hb (dvd_mul_left b a)
  have hsum : σ.cycleType.sum ≤ Fintype.card α :=
    σ.sum_cycleType ▸ Finset.card_le_univ _
  have hm2 := Perm.two_le_of_mem_cycleType hm
  have hk2 := Perm.two_le_of_mem_cycleType hk
  by_cases hmk : m = k
  · subst hmk
    have h1 : a * b ≤ m := Nat.le_of_dvd (by omega)
      (((Nat.coprime_primes ha hb).2 hab).mul_dvd_of_dvd_of_dvd hma hkb)
    have h2 := Multiset.le_sum_of_mem hm
    nlinarith [ha.two_le, hb.two_le]
  · have h1 := Nat.le_of_dvd (by omega) hma
    have h2 := Nat.le_of_dvd (by omega) hkb
    rw [← Multiset.cons_erase hm, Multiset.sum_cons] at hsum
    have h3 := Multiset.le_sum_of_mem ((Multiset.mem_erase_of_ne (Ne.symm hmk)).2 hk)
    omega

/-- **Torsion elements without a common cyclic subgroup.** -/
theorem exists_pair_not_mem_zpowers {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    ∃ (G : Type) (_ : Group G) (g h : G), g ≠ 1 ∧ h ≠ 1 ∧ g ^ a = 1 ∧ h ^ b = 1 ∧
      ∀ (x u v : G) (k l : ℤ), u * g ^ k * u⁻¹ ∈ Subgroup.zpowers x →
        v * h ^ l * v⁻¹ ∈ Subgroup.zpowers x → g ^ k = 1 ∨ h ^ l = 1 := by
  have := Fact.mk ha
  have := Fact.mk hb
  have key : ∀ {G : Type} [Group G] {g : G} {c : ℕ}, c.Prime → orderOf g = c → g ≠ 1 ∧ g ^ c = 1 :=
    fun {G} _ {g} {c} hc h =>
      ⟨fun h1 => hc.ne_one (by rw [← h, h1, orderOf_one]), h ▸ pow_orderOf_eq_one g⟩
  by_cases hab : a = b
  · subst hab
    refine ⟨Multiplicative (ZMod a × ZMod a), inferInstance, .ofAdd (1, 0), .ofAdd (0, 1),
      ?_, ?_, ?_, ?_, fun x u v k l hk hl => ?_⟩
    · simp [← ofAdd_zero]
    · simp [← ofAdd_zero]
    · simp [← ofAdd_nsmul, ← ofAdd_zero]
    · simp [← ofAdd_nsmul, ← ofAdd_zero]
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hk
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hl
    rw [mul_right_comm, mul_inv_cancel, one_mul, ← ofAdd_zsmul] at hi hj
    have hi' := congrArg Multiplicative.toAdd hi
    have hj' := congrArg Multiplicative.toAdd hj
    simp only [toAdd_zpow, toAdd_ofAdd, Prod.ext_iff, zsmul_eq_mul,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_intCast, Prod.snd_intCast, mul_one, mul_zero] at hi' hj'
    rcases eq_or_ne (k : ZMod a) 0 with hk0 | hk0
    · exact Or.inl (by simp [← ofAdd_zsmul, ← ofAdd_zero, hk0])
    have hx : (Multiplicative.toAdd x).2 = 0 :=
      (mul_eq_zero.1 hi'.2).resolve_left fun h0 => hk0 (by rw [← hi'.1, h0, zero_mul])
    exact Or.inr (by simp [← ofAdd_zsmul, ← ofAdd_zero, ← hj'.2, hx])
  · have hn : a ≤ a + b - 1 ∧ b ≤ a + b - 1 := by
      constructor <;> have := ha.two_le <;> have := hb.two_le <;> omega
    have hcard : Fintype.card (Perm (Fin (a + b - 1))) = (a + b - 1).factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Perm (Fin (a + b - 1))) a
      (hcard ▸ Nat.dvd_factorial ha.pos hn.1)
    obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card (G := Perm (Fin (a + b - 1))) b
      (hcard ▸ Nat.dvd_factorial hb.pos hn.2)
    refine ⟨_, inferInstance, g, h, (key ha hg).1, (key hb hh).1, (key ha hg).2, (key hb hh).2,
      fun x u v k l hk hl => or_iff_not_imp_left.2 fun hk1 => ?_⟩
    by_contra hl1
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hk
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hl
    have hord : ∀ {c : ℕ} (_ : Fact c.Prime) (z w : Perm (Fin (a + b - 1))) (m : ℤ),
        z ^ c = 1 → z ^ m ≠ 1 → orderOf (w * z ^ m * w⁻¹) = c := by
      intro c _ z w m hz hm
      refine orderOf_eq_prime ?_ fun h1 => hm (conj_eq_one_iff.1 h1)
      rw [conj_pow, ← zpow_natCast (z ^ m), ← zpow_mul, mul_comm m, zpow_mul, zpow_natCast, hz,
        one_zpow, mul_one, mul_inv_cancel]
    have hmul : orderOf (u * g ^ k * u⁻¹ * (v * h ^ l * v⁻¹)) = a * b := by
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime ?_ ?_, hord ⟨ha⟩ g u k (key ha hg).2 hk1,
        hord ⟨hb⟩ h v l (key hb hh).2 hl1]
      · rw [← hi, ← hj]
        exact (Commute.refl x).zpow_zpow i j
      · rw [hord ⟨ha⟩ g u k (key ha hg).2 hk1, hord ⟨hb⟩ h v l (key hb hh).2 hl1]
        exact (Nat.coprime_primes ha hb).2 hab
    exact not_mul_dvd_orderOf_perm ha hb hab (by simp only [Fintype.card_fin]; omega) _
      (dvd_of_eq hmul.symm)

end Group
