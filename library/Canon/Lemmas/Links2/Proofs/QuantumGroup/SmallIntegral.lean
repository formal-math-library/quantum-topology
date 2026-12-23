/-
The top form of the small quantum group of `sl₂` is its normalised left integral.
-/
import Canon.Bridge.Proofs.HenningsSmall.SmallIntegral

/-!
# The integral of the small quantum group `u_q(sl₂)`

The form `HenningsSmall.topForm` reads off the coefficient of an element at
`F ^ (ℓ-1) K⁻¹ E ^ (ℓ-1)`, times `ℓ`.  By the official definition `Hopf.IsLeftIntegralOn` it is the
left integral with the value `ℓ` at this monomial.

## Main statements

* `Published2.Links.QuantumGroup.eq_topForm_iff`
-/

noncomputable section

open UqSl2

namespace Published2.Links.QuantumGroup

/-- **The top form is the normalised left integral.**  For a primitive root of unity `q` of order
`ℓ` whose square has the same order, a linear form on `u_q(sl₂)` is `HenningsSmall.topForm` exactly
when it is a left integral in the official sense with the value `ℓ` at
`F ^ (ℓ-1) K⁻¹ E ^ (ℓ-1)`. -/
theorem eq_topForm_iff {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ] [IsSmallRoot q ℓ]
    (hq : IsPrimitiveRoot (q : k) ℓ) (φ : SmallU q ℓ →ₗ[k] k) :
    φ = HenningsSmall.topForm q hq ↔ Hopf.IsLeftIntegralOn k φ ∧
      φ (toSmall q ℓ (gen .F) ^ (ℓ - 1) * toSmall q ℓ (gen .Kinv) *
        toSmall q ℓ (gen .E) ^ (ℓ - 1)) = ℓ := by
  have hK : toSmall q ℓ (gen .Kinv) = toSmall q ℓ (gen .K) ^ (ℓ - 1) := by
    refine left_inv_eq_right_inv (a := toSmall q ℓ (gen .K)) ?_ ?_
    · rw [← map_mul, Kinv_mul_K, map_one]
    · rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le, ← map_pow, Small.toSmall_K_pow]
  have h : HenningsSmall.topForm q hq (toSmall q ℓ (gen .F) ^ (ℓ - 1) * toSmall q ℓ (gen .Kinv) *
      toSmall q ℓ (gen .E) ^ (ℓ - 1)) = ℓ := by
    rw [hK, HenningsSmall.topForm_monomial, if_pos ⟨rfl, rfl, by
      rw [Nat.cast_sub NeZero.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub, neg_add_cancel]⟩]
  constructor
  · rintro rfl
    exact ⟨HenningsSmall.isLeftIntegralOn_topForm hq, h⟩
  · rintro ⟨hφ, hv⟩
    obtain ⟨c, rfl⟩ := HenningsSmall.exists_eq_smul_topForm hq hφ
    rw [LinearMap.smul_apply, h, smul_eq_mul] at hv
    rw [mul_right_cancel₀ (b := (ℓ : k)) (fun h0 => HenningsSmall.natCast_order_ne_zero hq h0)
      (hv.trans (one_mul _).symm), one_smul]

end Published2.Links.QuantumGroup
