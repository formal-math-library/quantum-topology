/-
The weight idempotents of the small quantum group of `sl₂`.
-/
import Canon.Bridge.Proofs.HenningsSmall.Factorizable
import Canon.Bridge.Proofs.HenningsSmall.TruncReduction
import Canon.Published2.SmallSlTwo.WeightIdempotent

/-!
# The weight idempotents of the small quantum group

The proofs have two names for the idempotent of `u_ζ(sl₂)` on which `K` is `ζ ^ h`, for a weight
`h` modulo `ℓ`.  The official idempotent `π_j` is the one of the weight `h = -2j`, and since `ℓ` is
odd, every weight is of this form.

## Main results

* `Published2.Links.SmallSlTwo.weightProj_neg_two_mul`
* `Published2.Links.SmallSlTwo.smallWeightIdem_neg_two_mul`
* `Published2.Links.SmallSlTwo.exists_neg_two_mul_eq`
-/

open QuantumGroup QuantumGroup.SmallSlTwo HenningsSmall

namespace Published2.Links.SmallSlTwo

attribute [local instance] neZero_order

variable {k : Type*} [Field k] (ζ : kˣ) (ℓ : ℕ) [hodd : Fact (Odd ℓ)]
  [hζ : Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- **The idempotent of a weight.**  For every integer `j` the idempotent of the weight `-2j` of the
proofs is the official idempotent `π_j`. -/
theorem weightProj_neg_two_mul (j : ℤ) :
    weightProj ζ ℓ (-2 * j) = Published2.SmallSlTwo.weightIdempotent ζ ℓ j := by
  have hpow := hζ.out.pow_eq_one
  have key : ∀ i : ℕ, (ζ : k) ^ (2 * i * j : ℤ) • K ζ ℓ ^ i =
      rootExp ζ (-((i : ZMod ℓ) * (-2 * (j : ZMod ℓ)))) • K ζ ℓ ^ (i : ZMod ℓ).val := fun i => by
    rw [← K_pow_val, ← UqSl2.TruncU.rootExp_intCast hpow]
    congr 2
    push_cast
    ring
  rw [weightProj_eq, Published2.SmallSlTwo.weightIdempotent]
  refine congrArg _ (Eq.symm ?_)
  rw [Finset.sum_congr rfl fun i _ => key i]
  refine Finset.sum_nbij (fun i : ℕ => (i : ZMod ℓ)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    fun _ _ => rfl
  · intro a ha b hb h
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rcases ha.2.eq_or_lt with rfl | ha' <;> rcases hb.2.eq_or_lt with rfl | hb'
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hb'] at h'
      omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt ha'] at h'
      omega
    · rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h'
  · intro b _
    have hb := b.val_lt
    rcases Nat.eq_zero_or_pos b.val with h | h
    · exact ⟨ℓ, by simp [Nat.one_le_iff_ne_zero, NeZero.ne ℓ],
        by simp [(ZMod.val_eq_zero b).1 h]⟩
    · exact ⟨b.val, by simp [Nat.one_le_iff_ne_zero, h.ne', hb.le], by simp⟩

/-- **The second name of the idempotent.**  For every integer `j` the other idempotent of the weight
`-2j` of the proofs is the official idempotent `π_j` too. -/
theorem smallWeightIdem_neg_two_mul (j : ℤ) :
    smallWeightIdem ζ ℓ (-2 * j) = Published2.SmallSlTwo.weightIdempotent ζ ℓ j :=
  weightProj_neg_two_mul ζ ℓ j

omit [Fact (IsPrimitiveRoot (ζ : k) ℓ)] in
include hodd in
/-- **The weights.**  Since `ℓ` is odd, every weight modulo `ℓ` is `-2j` for some integer `j`. -/
theorem exists_neg_two_mul_eq (h : ZMod ℓ) : ∃ j : ℤ, -2 * (j : ZMod ℓ) = h := by
  obtain ⟨m, hm⟩ := hodd.out
  refine ⟨m * h.val, ?_⟩
  have h2 : (2 : ZMod ℓ) * m = -1 := by
    have : ((2 * m + 1 : ℕ) : ZMod ℓ) = 0 := by rw [← hm, ZMod.natCast_self]
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  push_cast
  rw [ZMod.natCast_zmod_val, neg_mul, ← mul_assoc, h2, neg_one_mul, neg_neg]

end Published2.Links.SmallSlTwo
