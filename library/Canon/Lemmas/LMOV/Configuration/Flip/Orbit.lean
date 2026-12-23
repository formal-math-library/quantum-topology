/-
The first return of an orbit to two marked points.
-/
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Linarith

/-!
# The first return to two points

A function on the points of the backward orbit of `t` under a permutation that keeps `[0, k)`,
constant until the orbit meets one of the points `t`, `u` again, takes at the point before `t` its
value at `u` when `u` lies on the orbit, and its value at `t` otherwise.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

namespace LMOV.Configuration.Flip

open Equiv

variable {σ : Perm ℕ} {k t u : ℕ} {α : Type*} {Φ : ℕ → α}

/-- The backward orbit stays below `k` and returns. -/
theorem exists_pos_inv_pow_eq (hk : ∀ p, σ p < k ↔ p < k) (ht : t < k) :
    ∃ M, 0 < M ∧ (σ⁻¹ ^ M) t = t := by
  have hmem : ∀ l : ℕ, (σ⁻¹ ^ l) t < k := fun l => by
    induction l with
    | zero => exact ht
    | succ l ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (hk _).1 (by rwa [Equiv.Perm.coe_inv, Equiv.apply_symm_apply])
  obtain ⟨a, -, b, -, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (k + 1)) (t := Finset.range k) (by simp)
    (f := fun l => (σ⁻¹ ^ l) t) fun l _ => Finset.mem_range.2 (hmem l)
  rcases Nat.lt_or_ge a b with h | h
  · refine ⟨b - a, by omega, (σ⁻¹ ^ a).injective ?_⟩
    rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
    exact he.symm
  · refine ⟨a - b, by omega, (σ⁻¹ ^ b).injective ?_⟩
    rw [← Perm.mul_apply, ← pow_add, show b + (a - b) = a by omega]
    exact he

/-- Until it meets `t` or `u` again the backward orbit of `t` keeps the value. -/
theorem eq_of_forall_not_hit (hΦ : ∀ q, (σ⁻¹.SameCycle t (σ q)) → σ q ≠ t → σ q ≠ u →
      Φ (σ q) = Φ q) :
    ∀ j, (∀ l, 0 < l → l ≤ j → (σ⁻¹ ^ l) t ≠ t ∧ (σ⁻¹ ^ l) t ≠ u) →
      Φ (σ⁻¹ t) = Φ ((σ⁻¹ ^ (j + 1)) t)
  | 0, _ => by rw [zero_add, pow_one]
  | j + 1, h => by
    rw [eq_of_forall_not_hit hΦ j fun l h0 hl => h l h0 (hl.trans (Nat.le_succ j))]
    obtain ⟨ht, hu⟩ := h (j + 1) (Nat.succ_pos j) le_rfl
    have e : σ ((σ⁻¹ ^ (j + 1 + 1)) t) = (σ⁻¹ ^ (j + 1)) t := by
      rw [pow_succ' σ⁻¹ (j + 1), Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
    have := hΦ ((σ⁻¹ ^ (j + 1 + 1)) t) (e ▸ ⟨(j + 1 : ℕ), by rw [zpow_natCast]⟩)
      (e ▸ ht) (e ▸ hu)
    rw [e] at this
    exact this

open Classical in
/-- **The first return.** -/
theorem first_return (hk : ∀ p, σ p < k ↔ p < k) (ht : t < k) (htu : t ≠ u)
    (hΦ : ∀ q, (σ⁻¹.SameCycle t (σ q)) → σ q ≠ t → σ q ≠ u → Φ (σ q) = Φ q) :
    Φ (σ⁻¹ t) = Φ (if σ.SameCycle t u then u else t) := by
  obtain ⟨M, hM, hret⟩ := exists_pos_inv_pow_eq hk ht
  have hex : ∃ l, 0 < l ∧ ((σ⁻¹ ^ l) t = t ∨ (σ⁻¹ ^ l) t = u) := ⟨M, hM, Or.inl hret⟩
  obtain ⟨h0, hhit⟩ := Nat.find_spec hex
  have hmin : ∀ l, 0 < l → l < Nat.find hex → (σ⁻¹ ^ l) t ≠ t ∧ (σ⁻¹ ^ l) t ≠ u :=
    fun l hl hlt => by
      have := Nat.find_min hex hlt
      exact ⟨fun e => this ⟨hl, Or.inl e⟩, fun e => this ⟨hl, Or.inr e⟩⟩
  have key := eq_of_forall_not_hit hΦ (Nat.find hex - 1) fun l hl hlt => hmin l hl (by omega)
  rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at key
  rw [key]
  congr 1
  split_ifs with h
  · rcases hhit with e | e
    · exfalso
      obtain ⟨z, hz⟩ := Perm.sameCycle_inv.2 h
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, ((J : ℕ) : ℤ) = z % (Nat.find hex : ℤ) :=
        ⟨(z % (Nat.find hex : ℤ)).toNat, Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))⟩
      have hfix : ∀ w : ℤ, ((σ⁻¹ ^ Nat.find hex) ^ w) t = t := fun w =>
        Perm.zpow_apply_eq_self_of_apply_eq_self e w
      have hJ' : (σ⁻¹ ^ J) t = u := by
        conv_rhs => rw [← hz, ← Int.emod_add_mul_ediv z (Nat.find hex : ℤ), zpow_add, zpow_mul,
          Perm.mul_apply, zpow_natCast, hfix, ← hJ, zpow_natCast]
      have hlt : J < Nat.find hex := by
        have := Int.emod_lt_of_pos z (show (0 : ℤ) < Nat.find hex by omega)
        omega
      rcases Nat.eq_zero_or_pos J with rfl | hpos
      · exact htu hJ'
      · exact (hmin J hpos hlt).2 hJ'
    · exact e
  · rcases hhit with e | e
    · exact e
    · exact absurd (Perm.sameCycle_inv.1 ⟨(Nat.find hex : ℤ), by rwa [zpow_natCast]⟩) h

end LMOV.Configuration.Flip
