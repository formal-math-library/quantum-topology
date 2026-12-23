/-
Conjugation between the twists of two strands with a prescribed permutation.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.Pure
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Conjugating the twists of two strands

If a permutation carries the pair `s', t'` to the pair `s, t`, then some braid with this
permutation conjugates `A s' t'` to `A s t`: both are conjugates of the square of the first
generator, and the permutations of the braids that commute with it are all that keep the first
pair.

## Main results

* `FloerTheory.AbsoluteGrading.exists_conj_A_eq`: the conjugating braid.
-/

open Braid Braid.PureBraidGroup Equiv

namespace FloerTheory.AbsoluteGrading

variable {n : ℕ}

/-- The first generator. -/
private def sigma0 (h : 2 ≤ n) : BraidGroup n := BraidGroup.σ ⟨0, by omega⟩

/-- Every generator is a conjugate of the first. -/
private theorem exists_σ_eq_conj (h : 2 ≤ n) : ∀ k (hk : k < n - 1),
    ∃ q, BraidGroup.σ (⟨k, hk⟩ : Fin (n - 1)) = q * sigma0 h * q⁻¹
  | 0, _ => ⟨1, by simp [sigma0]⟩
  | k + 1, hk => by
    obtain ⟨q, hq⟩ := exists_σ_eq_conj h k (by omega)
    refine ⟨BraidGroup.σ (⟨k, by omega⟩ : Fin (n - 1)) * BraidGroup.σ ⟨k + 1, hk⟩ * q, ?_⟩
    refine (BraidGroup.σ_eq_conj (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl).trans
      ((congrArg (fun z => BraidGroup.σ (⟨k, by omega⟩ : Fin (n - 1)) * BraidGroup.σ ⟨k + 1, hk⟩ *
        z * (BraidGroup.σ (⟨k, by omega⟩ : Fin (n - 1)) * BraidGroup.σ ⟨k + 1, hk⟩)⁻¹) hq).trans ?_)
    group

/-- A twist of two strands is a conjugate of the square of the first generator by a braid whose
permutation carries the first pair to the two strands. -/
private theorem exists_A_eq_conj (h : 2 ≤ n) {s t : Fin n} (hst : s < t) :
    ∃ q, A s t = q * sigma0 h ^ 2 * q⁻¹ ∧
      BraidGroup.toPerm n (q * sigma0 h * q⁻¹) = swap s t := by
  obtain ⟨t, ht⟩ := t
  obtain ⟨s, hs⟩ := s
  have hst' : s + 1 ≤ t := hst
  clear hst
  induction t, hst' using Nat.le_induction with
  | base =>
    obtain ⟨q, hq⟩ := exists_σ_eq_conj h s (by omega)
    refine ⟨q, ?_, ?_⟩
    · exact (A_adjacent (n := n) ⟨s, by omega⟩).trans (by rw [hq, pow_two, pow_two]; group)
    · rw [← hq, BraidGroup.toPerm_σ_eq_swap]
  | succ t hst ih =>
    obtain ⟨q, hA, hq⟩ := ih (by omega)
    have hlt : (⟨s, hs⟩ : Fin n) < ⟨t, by omega⟩ := hst
    refine ⟨BraidGroup.σ (⟨t, by omega⟩ : Fin (n - 1)) * q, ?_, ?_⟩
    · rw [A_succ_right hlt ht, hA]
      group
    · rw [show BraidGroup.σ (⟨t, by omega⟩ : Fin (n - 1)) * q * sigma0 h *
          (BraidGroup.σ (⟨t, by omega⟩ : Fin (n - 1)) * q)⁻¹ =
          BraidGroup.σ (⟨t, by omega⟩ : Fin (n - 1)) * (q * sigma0 h * q⁻¹) *
            (BraidGroup.σ (⟨t, by omega⟩ : Fin (n - 1)))⁻¹ by group,
        map_mul, map_mul, map_inv, hq, ← swap_apply_apply, BraidGroup.toPerm_σ_eq_swap,
        swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
        swap_apply_left]

/-- Every permutation that commutes with the exchange of the first two points is that of a braid
commuting with the first generator. -/
private theorem exists_commute_toPerm_eq (h : 2 ≤ n) {ρ : Perm (Fin n)}
    (hρ : Commute ρ (BraidGroup.toPerm n (sigma0 h))) :
    ∃ r, Commute r (sigma0 h) ∧ BraidGroup.toPerm n r = ρ := by
  let C : Subgroup (Perm (Fin n)) :=
    (Subgroup.centralizer ({sigma0 h} : Set (BraidGroup n))).map (BraidGroup.toPerm n)
  suffices ρ ∈ C by
    obtain ⟨r, hr, rfl⟩ := this
    exact ⟨r, Subgroup.mem_centralizer_singleton_iff.1 hr, rfl⟩
  set x₀ : Fin n := ⟨0, by omega⟩
  set x₁ : Fin n := ⟨1, by omega⟩
  have hswap : BraidGroup.toPerm n (sigma0 h) = swap x₀ x₁ := BraidGroup.toPerm_σ_eq_swap _
  have h01 : swap x₀ x₁ ∈ C := ⟨sigma0 h,
    Subgroup.mem_centralizer_singleton_iff.2 rfl, hswap⟩
  have hgen : ∀ k (hk : k + 1 < n), 2 ≤ k →
      swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ ∈ C := fun k hk hk2 =>
    ⟨BraidGroup.σ ⟨k, by omega⟩, Subgroup.mem_centralizer_singleton_iff.2
      (BraidGroup.σ_comm (i := ⟨0, by omega⟩) (by simpa using hk2)).symm,
      BraidGroup.toPerm_σ_eq_swap _⟩
  have hfar : ∀ a b : Fin n, 2 ≤ a.val → a < b → swap a b ∈ C := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ (h2 : 2 ≤ a) hab
    have hab' : a + 1 ≤ b := hab
    clear hab
    induction b, hab' using Nat.le_induction with
    | base => exact hgen a hb h2
    | succ b hab ih =>
      have he : swap (⟨a, ha⟩ : Fin n) ⟨b + 1, hb⟩ = swap (⟨b, by omega⟩ : Fin n) ⟨b + 1, hb⟩ *
          swap (⟨a, ha⟩ : Fin n) ⟨b, by omega⟩ * (swap (⟨b, by omega⟩ : Fin n) ⟨b + 1, hb⟩)⁻¹ := by
        rw [← swap_apply_apply, swap_apply_left,
          swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
      rw [he]
      exact mul_mem (mul_mem (hgen b hb (by omega)) (ih (by omega)))
        (inv_mem (hgen b hb (by omega)))
  have hfix : ∀ π : Perm (Fin n), π x₀ = x₀ → π x₁ = x₁ → π ∈ C := fun π h₀ h₁ => by
    have hp : ∀ x, 2 ≤ (π x).val ↔ 2 ≤ x.val := fun x => by
      have e₀ : π x = x₀ ↔ x = x₀ := ⟨fun e => π.injective (e.trans h₀.symm), fun e => e ▸ h₀⟩
      have e₁ : π x = x₁ ↔ x = x₁ := ⟨fun e => π.injective (e.trans h₁.symm), fun e => e ▸ h₁⟩
      simp only [x₀, x₁, Fin.ext_iff] at e₀ e₁
      omega
    rw [← Perm.ofSubtype_subtypePerm (p := fun x : Fin n => 2 ≤ x.val) (f := π) hp fun x hx => by
      by_contra hlt
      rcases (by omega : x.val = 0 ∨ x.val = 1) with e | e
      · exact hx (by rw [show x = x₀ from Fin.ext e, h₀])
      · exact hx (by rw [show x = x₁ from Fin.ext e, h₁])]
    induction Perm.subtypePerm (p := fun x : Fin n => 2 ≤ x.val) π hp using
      Perm.swap_induction_on with
    | one => simp
    | swap_mul f a b hab ih =>
      rw [map_mul, Perm.ofSubtype_swap_eq]
      refine mul_mem ?_ ih
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hab) with hl | hl
      · exact hfar _ _ a.2 hl
      · rw [swap_comm]
        exact hfar _ _ b.2 hl
  have hc : swap (ρ x₀) (ρ x₁) = swap x₀ x₁ := by
    rw [swap_apply_apply, ← hswap, hρ.eq, mul_inv_cancel_right]
  have hne : x₀ ≠ x₁ := by simp [x₀, x₁]
  have hor : (ρ x₀ = x₀ ∧ ρ x₁ = x₁) ∨ (ρ x₀ = x₁ ∧ ρ x₁ = x₀) := by
    have e₀ := congrArg (fun p : Perm (Fin n) => p (ρ x₀)) hc
    have e₁ := congrArg (fun p : Perm (Fin n) => p (ρ x₁)) hc
    simp only [swap_apply_left, swap_apply_right] at e₀ e₁
    rcases eq_or_ne (ρ x₀) x₀ with a | a
    · rw [a, swap_apply_left] at e₀
      exact Or.inl ⟨a, e₀⟩
    rcases eq_or_ne (ρ x₀) x₁ with b | b
    · rw [b, swap_apply_right] at e₀
      exact Or.inr ⟨b, e₀⟩
    · rw [swap_apply_of_ne_of_ne a b] at e₀
      exact absurd (ρ.injective e₀.symm) hne
  rcases hor with ⟨a, b⟩ | ⟨a, b⟩
  · exact hfix ρ a b
  · have := mul_mem h01 (hfix (swap x₀ x₁ * ρ) (by simp [a]) (by simp [b]))
    rwa [swap_mul_self_mul] at this

/-- **A permutation carrying one pair to another is that of a braid conjugating their twists.** -/
theorem exists_conj_A_eq {s t s' t' : Fin n} (h' : s' ≠ t') (π : Perm (Fin n)) (hs : π s' = s)
    (ht : π t' = t) :
    ∃ q, BraidGroup.toPerm n q = π ∧ q * A s' t' * q⁻¹ = A s t := by
  have h2 : 2 ≤ n := by
    by_contra hn
    exact h' (Fin.ext (by omega))
  have key : ∀ {a b : Fin n}, a ≠ b → ∃ q, A a b = q * sigma0 h2 ^ 2 * q⁻¹ ∧
      BraidGroup.toPerm n (q * sigma0 h2 * q⁻¹) = swap a b := fun {a b} hab => by
    rcases lt_or_gt_of_ne hab with hl | hl
    · exact exists_A_eq_conj h2 hl
    · rw [A_symm, swap_comm]
      exact exists_A_eq_conj h2 hl
  obtain ⟨q', hA', hq'⟩ := key h'
  obtain ⟨q, hA, hq⟩ := key (a := s) (b := t) (fun e => h' (π.injective (hs ▸ ht ▸ e)))
  set f := BraidGroup.toPerm n
  rw [map_mul, map_mul, map_inv] at hq hq'
  have hρ : Commute ((f q)⁻¹ * π * f q') (f (sigma0 h2)) := by
    have e : π * (f q' * f (sigma0 h2) * (f q')⁻¹) * π⁻¹ = f q * f (sigma0 h2) * (f q)⁻¹ := by
      rw [hq, hq', ← swap_apply_apply, hs, ht]
    show _ * _ = _ * _
    calc (f q)⁻¹ * π * f q' * f (sigma0 h2)
        = (f q)⁻¹ * (π * (f q' * f (sigma0 h2) * (f q')⁻¹) * π⁻¹) * π * f q' := by group
      _ = f (sigma0 h2) * ((f q)⁻¹ * π * f q') := by rw [e]; group
  obtain ⟨r, hr, hπ⟩ := exists_commute_toPerm_eq h2 hρ
  refine ⟨q * r * q'⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hπ]
    group
  · rw [hA', hA]
    calc q * r * q'⁻¹ * (q' * sigma0 h2 ^ 2 * q'⁻¹) * (q * r * q'⁻¹)⁻¹
        = q * (r * sigma0 h2 ^ 2) * r⁻¹ * q⁻¹ := by group
      _ = q * sigma0 h2 ^ 2 * q⁻¹ := by rw [(hr.pow_right 2).eq]; group

end FloerTheory.AbsoluteGrading
