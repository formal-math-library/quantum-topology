/-
Leading exponents and valuations with one-dimensional leaves.
-/
import Canon.Other.Proofs.Lemmas.Algebra.LeadingTerm.Exponent
import Canon.Published3.Algebra.OneDimensionalLeaves
import Mathlib.Algebra.Order.Monoid.ToMulBot

/-!
# Leading exponents

The proofs write a valuation additively, with values in `WithBot Γ` for an ordered group `Γ`, and
the official notion is for Mathlib's valuations, which are written multiplicatively.

## Main results

* `Published3.Links.isLeadingExponent_iff`: a leading exponent is a valuation with one-dimensional
  leaves and values in `Γ`, written additively.
-/

namespace Published3.Links

open Multiplicative WithZero

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {k A : Type*} [Field k] [Ring A] [Nontrivial A] [Algebra k A]

/-- **Leading exponents agree** with the official valuations: a function `ν` with values in an
ordered group `Γ` and `-∞` is a leading exponent exactly when, written multiplicatively, it is a
valuation with one-dimensional leaves. -/
theorem isLeadingExponent_iff (ν : A → WithBot Γ) :
    Canon.IsLeadingExponent k ν ↔ ∃ v : Valuation A (WithZero (Multiplicative Γ)),
      HasOneDimensionalLeaves k v ∧ ∀ a, toMulBot (v a) = ofAdd (ν a) := by
  constructor
  · intro h
    have h1 : ν 1 = 0 := by
      have h2 := h.map_mul 1 1
      obtain ⟨γ, hγ⟩ := WithBot.ne_bot_iff_exists.1 (h.ne_bot (one_ne_zero (α := A)))
      rw [mul_one, ← hγ, ← WithBot.coe_add, WithBot.coe_inj, left_eq_add] at h2
      rw [← hγ, h2, WithBot.coe_zero]
    let v : Valuation A (WithZero (Multiplicative Γ)) :=
      { toFun := fun a => toMulBot.symm (ofAdd (ν a))
        map_zero' := by rw [h.map_zero, toMulBot_symm_bot]
        map_one' := by rw [h1, ofAdd_zero, map_one]
        map_mul' := fun a b => by rw [h.map_mul, ofAdd_add, map_mul]
        map_add_le_max' := fun a b => h.add_le a b }
    refine ⟨v, ⟨⟨fun c hc => ?_⟩, fun f g hf hfg => ?_⟩, fun a => MulEquiv.apply_symm_apply _ _⟩
    · change toMulBot.symm (ofAdd (ν (algebraMap k A c))) = 1
      rw [Algebra.algebraMap_eq_smul_one, h.map_smul c hc, h1, ofAdd_zero, map_one]
    · obtain ⟨c, hc⟩ := h.exists_smul_sub_lt f g hf hfg
      exact ⟨c, hc.trans_eq hfg⟩
  · rintro ⟨v, hv, hvν⟩
    have hle {a b : A} : ν a ≤ ν b ↔ v a ≤ v b := by
      rw [← toMulBot_le, hvν, hvν, ofAdd_le]
    have hlt {a b : A} : ν a < ν b ↔ v a < v b := by
      rw [← toMulBot_lt, hvν, hvν, ofAdd_lt]
    have heq {a b : A} : ν a = ν b ↔ v a = v b := by
      rw [← toMulBot.injective.eq_iff, hvν, hvν, ofAdd.injective.eq_iff]
    have h0 : ν 0 = ⊥ := ofAdd.injective (by rw [← hvν, map_zero, toMulBot_zero])
    refine ⟨fun a => ⟨fun ha => ?_, fun ha => ha ▸ h0⟩, fun a b => ?_, fun c hc a => ?_,
      fun a b => ?_, fun a b ha hab => ?_⟩
    · by_contra hne
      obtain ⟨c, hc⟩ := hv.exists_lt a a hne rfl
      rw [← hlt, ha] at hc
      exact not_lt_bot hc
    · exact le_max_iff.2 ((le_max_iff.1 (v.map_add a b)).imp hle.2 hle.2)
    · rw [heq, Algebra.smul_def, map_mul, hv.eq_one c hc, one_mul]
    · exact ofAdd.injective (by rw [← hvν, map_mul, map_mul, hvν, hvν, ofAdd_add])
    · obtain ⟨c, hc⟩ := hv.exists_lt a b ha (heq.1 hab)
      exact ⟨c, hab ▸ hlt.2 hc⟩

end Published3.Links
