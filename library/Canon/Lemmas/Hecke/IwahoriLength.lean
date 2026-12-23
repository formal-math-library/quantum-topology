/-
The length of the identity and of the simple reflections in the Iwahori–Weyl group.
-/
import Canon.GroupTheory.Coxeter.Bruhat

/-!
# Lengths in the Iwahori–Weyl group

For a root datum `P` with a base `b`, the identity of the Iwahori–Weyl group has length `0`, and
the reflection `s_α` of the coweights in a simple root `α` has length `1` when `P` is reduced:
`s_α` permutes the positive roots other than `α`. The affine reflections `s_{α,n}` of the
coweights are involutions, and `s_{α,0} = s_α`. The translation by a coweight `v` has length
`Σ_{α > 0} |⟨α, v⟩|`; without roots the Iwahori–Weyl group consists of the translations and every
length is `0`.
-/

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- `⟨α, s_β v⟩ = ⟨s_β α, v⟩` for roots `α`, `β` and a coweight `v`. -/
theorem root'_coreflection (i j : ι) (v : N) :
    P.root' j (P.coreflection i v) = P.root' (P.reflectionPerm i j) v := by
  rw [coreflection_apply, map_sub, map_smul, root', root', root', root_reflectionPerm,
    reflection_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    root_coroot_eq_pairing, coroot', LinearMap.flip_apply, root_coroot_eq_pairing, smul_eq_mul,
    smul_eq_mul, mul_comm]

/-- The affine reflection `s_{α,0}` of the coweights is the reflection `s_α`. -/
theorem flip_affineReflection_zero (i : ι) :
    P.flip.affineReflection i 0 = (P.coreflection i).toAffineEquiv := by
  ext v
  rw [affineReflection_apply, zero_smul, zero_add]
  rfl

/-- The affine reflections `s_{α,n}` of the coweights are involutions. -/
theorem flip_affineReflection_mul_self (i : ι) (n : ℤ) :
    P.flip.affineReflection i n * P.flip.affineReflection i n = 1 := by
  ext v
  have h : ∀ w : N, P.flip.affineReflection i n w = n • P.coroot i + P.coreflection i w :=
    fun w => rfl
  rw [AffineEquiv.coe_mul, Function.comp_apply, h, h, map_add, map_zsmul, coreflection_apply_self,
    AffineEquiv.coe_one, id_eq, smul_neg, ← add_assoc, add_neg_cancel, zero_add,
    ← LinearEquiv.mul_apply, ← sq, coreflection_sq]
  rfl

/-- The translation by the coweight `v`, an element of the Iwahori–Weyl group. -/
def iwahoriTranslation (v : N) : P.iwahoriWeylGroup :=
  ⟨AffineEquiv.constVAdd ℤ N v, Subgroup.subset_closure (Or.inl ⟨v, rfl⟩)⟩

/-- The value of `iwahoriTranslation`. -/
theorem coe_iwahoriTranslation (v : N) :
    (P.iwahoriTranslation v : N ≃ᵃ[ℤ] N) = AffineEquiv.constVAdd ℤ N v := rfl

/-- The translations compose by adding the coweights. -/
theorem iwahoriTranslation_mul (v w : N) :
    P.iwahoriTranslation v * P.iwahoriTranslation w = P.iwahoriTranslation (v + w) := by
  apply Subtype.ext
  apply AffineEquiv.ext
  intro x
  rw [Subgroup.coe_mul, coe_iwahoriTranslation, coe_iwahoriTranslation, coe_iwahoriTranslation,
    AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply,
    AffineEquiv.constVAdd_apply, AffineEquiv.constVAdd_apply, add_vadd]

/-- The translation by `0` is the identity. -/
theorem iwahoriTranslation_zero : P.iwahoriTranslation 0 = 1 := by
  apply Subtype.ext
  apply AffineEquiv.ext
  intro x
  rw [coe_iwahoriTranslation, AffineEquiv.constVAdd_apply, zero_vadd, Subgroup.coe_one,
    AffineEquiv.coe_one, id_eq]

/-- Different coweights give different translations. -/
theorem iwahoriTranslation_injective : Function.Injective P.iwahoriTranslation := fun v w h => by
  have h1 := congrArg (fun x : P.iwahoriWeylGroup => (x : N ≃ᵃ[ℤ] N) 0) h
  simpa [coe_iwahoriTranslation] using h1

/-- Without roots every element of the Iwahori–Weyl group is a translation. -/
theorem exists_eq_iwahoriTranslation_of_isEmpty [IsEmpty ι] (x : P.iwahoriWeylGroup) :
    ∃ v, x = P.iwahoriTranslation v := by
  have hle : P.iwahoriWeylGroup ≤ (AffineEquiv.constVAddHom ℤ N).range := by
    rw [iwahoriWeylGroup, Subgroup.closure_le]
    rintro _ (⟨v, rfl⟩ | ⟨i, -⟩)
    · exact ⟨Multiplicative.ofAdd v, rfl⟩
    · exact isEmptyElim i
  obtain ⟨v, hv⟩ := hle x.2
  exact ⟨Multiplicative.toAdd v, Subtype.ext hv.symm⟩

variable [Fintype ι] (b : P.Base)

/-- The identity of the Iwahori–Weyl group has length `0`. -/
theorem iwahoriLength_coe_one :
    P.iwahoriLength b ((1 : P.iwahoriWeylGroup) : N ≃ᵃ[ℤ] N) = 0 := by
  classical
  unfold iwahoriLength
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [if_pos ⟨i, (Finset.mem_filter.1 hi).2, fun v => rfl⟩, Subgroup.coe_one, AffineEquiv.coe_one,
    id_eq, map_zero, Int.natAbs_zero]

/-- In a reduced root datum the reflection `s_α` of the coweights in a simple root `α` has length
`1`. -/
theorem iwahoriLength_coreflection_of_mem_support [P.IsReduced] {i : ι} (hi : i ∈ b.support) :
    P.iwahoriLength b (P.coreflection i).toAffineEquiv = 1 := by
  classical
  have hipos : b.IsPos i := Base.isPos_of_mem_support hi
  have hneg : ¬ b.IsPos (P.reflectionPerm i i) := by
    have h : b.height (P.reflectionPerm i i) = -b.height i := b.height_reflectionPerm_self i
    rw [Base.isPos_iff, h, Base.height_one_of_mem_support hi]
    omega
  have hinj : ∀ j j' : ι, (∀ v, P.root' j v = P.root' j' v) → j = j' := fun j j' h =>
    P.root.injective ((LinearMap.IsPerfPair.bijective_left P.toLinearMap).1 (LinearMap.ext h))
  have hcond : ∀ j, b.IsPos j → ((∃ j', b.IsPos j' ∧
      ∀ v, P.root' j ((P.coreflection i).toAffineEquiv.linear v) = P.root' j' v) ↔ j ≠ i) := by
    intro j hj
    constructor
    · rintro ⟨j', hj', h⟩ rfl
      have h' : P.reflectionPerm j j = j' := hinj _ _ fun v => by
        rw [← h v]
        exact (P.root'_coreflection j j v).symm
      exact hneg (h' ▸ hj')
    · intro hji
      exact ⟨P.reflectionPerm i j, hj.reflectionPerm hi hji, fun v => P.root'_coreflection i j v⟩
  unfold iwahoriLength
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hipos⟩)]
  · rw [if_neg (fun h => ((hcond i hipos).1 h) rfl)]
    simp
  · intro j hj hji
    rw [if_pos ((hcond j (Finset.mem_filter.1 hj).2).2 hji)]
    simp

open Classical in
/-- The translation by a coweight `v` has length `Σ_{α > 0} |⟨α, v⟩|`. -/
theorem iwahoriLength_iwahoriTranslation (v : N) :
    P.iwahoriLength b (P.iwahoriTranslation v) =
      ∑ i ∈ Finset.univ.filter b.IsPos, (P.root' i v).natAbs := by
  unfold iwahoriLength
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [if_pos ⟨i, (Finset.mem_filter.1 hi).2, fun _ => rfl⟩, coe_iwahoriTranslation,
    AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero]

/-- Without roots every length is `0`. -/
theorem iwahoriLength_eq_zero_of_isEmpty [IsEmpty ι] (x : N ≃ᵃ[ℤ] N) :
    P.iwahoriLength b x = 0 := by
  classical
  unfold iwahoriLength
  rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty]

end RootPairing
