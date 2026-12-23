/-
The flattenings of a tetrahedron whose vertices get other numbers.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Cover

/-!
# Renumbered tetrahedra and their flattenings

If the vertices of an ideal tetrahedron get other numbers, its three pairs of opposite edges are
permuted.  The log-parameters, with the sign of the permutation, are again those of a flattening.

## Main results

* `FurtherTheory.FlattenedBlochGroup.exists_equiv_logParam`: the flattenings after a permutation.
-/

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex

open scoped Real

/-- **Renumbered tetrahedra.**  Permuting the three log-parameters of the flattenings, with the sign
of the permutation, permutes the flattenings.  The parities go with the log-parameters. -/
theorem exists_equiv_logParam (σ : Equiv.Perm (Fin 3)) : ∃ Φ : Flattening ≃ Flattening, ∀ F k,
    (Φ F).logParam (σ k) = (Equiv.Perm.sign σ : ℤ) * F.logParam k ∧
      (Φ F).parity (σ k) = F.parity k := by
  let P (σ : Equiv.Perm (Fin 3)) : Prop := ∀ F : Flattening, ∃ G : Flattening, ∀ k,
    G.logParam (σ k) = (Equiv.Perm.sign σ : ℤ) * F.logParam k ∧ G.parity (σ k) = F.parity k
  have hmul {σ τ : Equiv.Perm (Fin 3)} (hσ : P σ) (hτ : P τ) : P (σ * τ) := fun F => by
    obtain ⟨G, hG⟩ := hτ F
    obtain ⟨H, hH⟩ := hσ G
    refine ⟨H, fun k => ⟨(hH _).1.trans ?_, (hH _).2.trans (hG k).2⟩⟩
    rw [(hG k).1, Equiv.Perm.sign_mul]
    push_cast
    ring
  have h₀ : P (Equiv.swap 0 1) := fun F => by
    refine ⟨⟨⟨1 - F.z.1, sub_ne_zero.2 F.z.2.2.symm, fun h => F.z.2.1 (sub_eq_self.1 h)⟩, -F.q,
      -F.p⟩, fun k => ?_⟩
    have h2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
    fin_cases k <;> simp [Flattening.logParam, Flattening.parity, h2, hs]
    exacts [by ring, by ring, ⟨by ring, add_comm _ _⟩]
  have h₁ : P (Equiv.swap 1 2) := fun F => by
    have hz := F.z.2.1
    have hz' := sub_ne_zero.2 F.z.2.2.symm
    have hi : 1 - F.z.1⁻¹ ≠ 0 := sub_ne_zero.2 fun h => F.z.2.2 (inv_eq_one.1 h.symm)
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (show exp (-log F.z.1) = exp (log F.z.1⁻¹) by
      rw [exp_neg, exp_log hz, exp_log (inv_ne_zero hz)])
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (show exp (log F.z.1 - log (1 - F.z.1)) =
      exp (-log (1 - F.z.1⁻¹) + π * I) by
        rw [exp_sub, exp_add, exp_neg, exp_log hz, exp_log hz', exp_log hi, exp_pi_mul_I]
        have h := sub_ne_zero.2 F.z.2.2
        field_simp
        ring)
    refine ⟨⟨⟨F.z.1⁻¹, inv_ne_zero hz, fun h => F.z.2.2 (inv_eq_one.1 h)⟩, 2 * m - F.p,
      2 * n + 1 + F.p + F.q⟩, fun k => ?_⟩
    have h0 : (2 : ZMod 2) = 0 := rfl
    have h2 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hs : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
    fin_cases k <;> simp [Flattening.logParam, Flattening.parity, h2, hs]
    exacts [⟨by linear_combination -hm, by linear_combination (m - F.p : ZMod 2) * h0⟩,
      ⟨by linear_combination hm + hn, by linear_combination (m + n + 1 : ZMod 2) * h0⟩,
      ⟨by linear_combination -hn, by linear_combination (n : ZMod 2) * h0⟩]
  have hP (σ : Equiv.Perm (Fin 3)) : P σ := by
    have h : ∀ σ : Equiv.Perm (Fin 3), σ = Equiv.swap 0 1 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 ∨
        σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    obtain rfl | rfl | rfl | rfl | rfl | rfl := h σ
    exacts [hmul h₀ h₀, h₀, h₁, hmul h₀ h₁, hmul h₁ h₀, hmul (hmul h₀ h₁) h₀]
  choose f hf using hP
  have hinv (σ : Equiv.Perm (Fin 3)) (F : Flattening) : f σ⁻¹ (f σ F) = F := by
    refine logParam_injective (funext fun k => ?_)
    have h := (hf σ⁻¹ (f σ F) (σ k)).1
    have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
    rwa [(hf σ F k).1, Equiv.Perm.sign_inv, ← mul_assoc, hs, one_mul, Equiv.Perm.inv_def,
      Equiv.symm_apply_apply] at h
  exact ⟨⟨f σ, f σ⁻¹, hinv σ, fun F => by simpa using hinv σ⁻¹ F⟩, hf σ⟩

end FurtherTheory.FlattenedBlochGroup
