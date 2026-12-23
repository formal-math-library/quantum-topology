/-
The transfer of a two-cycle to a subgroup of finite index.
-/
import Canon.Lemmas.GroupHomology.CommutatorClass
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Two-cycles of subgroups of finite index

Let `H` have finite index in `G` and let `A`, `B` be homomorphisms of `G` to the integers.  A
two-cycle of `G` has a transfer, a two-cycle of `H`, on which the product of the restrictions of
`A` and `B` takes the index times the original value.  So a subgroup of finite index of a surface
group has, as the group itself, two homomorphisms to the integers with a product that is not zero
on some two-cycle.

## Main statement

* `GarsideBaxter.HigherTeichmuller.exists_cycle_homPairing_ne_zero`
-/

open Finsupp groupHomology

noncomputable section

namespace GarsideBaxter.HigherTeichmuller

variable {G : Type} [Group G] (H : Subgroup G)

/-- The element of `H` through which `g` carries the chosen representative of the coset `q` to
that of `g • q`. -/
private def shift (g : G) (q : G ⧸ H) : H :=
  ⟨(g • q).out⁻¹ * (g * q.out), by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← MulAction.Quotient.coe_smul_out]
    rfl⟩

/-- The elements of `H` through which elements of `G` carry the coset representatives form
a cocycle. -/
private theorem shift_mul (g h : G) (q : G ⧸ H) :
    shift H (g * h) q = shift H g (h • q) * shift H h q := by
  ext
  simp [shift, mul_smul, mul_assoc]

/-- The value of a homomorphism at `shift H g q`, by the values at `g` and at the two
representatives. -/
private theorem toAdd_apply_shift (A : G →* Multiplicative ℤ) (g : G) (q : G ⧸ H) :
    (A (shift H g q : G)).toAdd =
      (A g).toAdd + (A q.out).toAdd - (A (g • q).out).toAdd := by
  simp [shift]
  ring

variable [Fintype (G ⧸ H)]

/-- The transfer of one-chains. -/
private def chainOne : (G →₀ ℤ) →ₗ[ℤ] H →₀ ℤ :=
  Finsupp.lsum ℤ fun g => ∑ q : G ⧸ H, Finsupp.lsingle (shift H g q)

/-- The transfer of two-chains. -/
private def chainTwo : (G × G →₀ ℤ) →ₗ[ℤ] H × H →₀ ℤ :=
  Finsupp.lsum ℤ fun x => ∑ q : G ⧸ H, Finsupp.lsingle (shift H x.1 (x.2 • q), shift H x.2 q)

/-- The transfer of a basic one-chain. -/
private theorem chainOne_single (g : G) (n : ℤ) :
    chainOne H (single g n) = ∑ q : G ⧸ H, single (shift H g q) n := by
  simp [chainOne]

/-- The transfer of a basic two-chain. -/
private theorem chainTwo_single (x : G × G) (n : ℤ) :
    chainTwo H (single x n) =
      ∑ q : G ⧸ H, single (shift H x.1 (x.2 • q), shift H x.2 q) n := by
  simp [chainTwo]

/-- The transfer of chains commutes with the boundary from two-chains to one-chains. -/
private theorem d₂₁_chainTwo (z : G × G →₀ ℤ) :
    d₂₁ (Rep.trivial ℤ H ℤ) (chainTwo H z) = chainOne H (d₂₁ (Rep.trivial ℤ G ℤ) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single x n =>
    obtain ⟨g, h⟩ := x
    rw [chainTwo_single, map_sum]
    erw [d₂₁_single_trivial]
    rw [map_add, map_sub, chainOne_single, chainOne_single, chainOne_single,
      ← Finset.sum_sub_distrib,
      ← Equiv.sum_comp (MulAction.toPerm h) fun q => single (shift H g q) n,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    erw [d₂₁_single_trivial]
    rw [shift_mul]
    rfl

/-- The correction of the value of a product under transfer. -/
private def correction (A B : G →* Multiplicative ℤ) : (G →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun g => (∑ q : G ⧸ H,
    ((A (g • q).out).toAdd - (A q.out).toAdd) * (B q.out).toAdd) • LinearMap.id

/-- Transfer multiplies the pairing of two homomorphisms by the index, up to a term that depends
only on the boundary. -/
private theorem homPairing_chainTwo (A B : G →* Multiplicative ℤ) (z : G × G →₀ ℤ) :
    homPairing (A.comp H.subtype) (B.comp H.subtype) (chainTwo H z) =
      Fintype.card (G ⧸ H) * homPairing A B z +
        correction H A B (d₂₁ (Rep.trivial ℤ G ℤ) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]; ring
  | single x n =>
    obtain ⟨g, h⟩ := x
    rw [chainTwo_single, map_sum]
    erw [d₂₁_single_trivial]
    simp only [homPairing_single, MonoidHom.comp_apply, Subgroup.coe_subtype, toAdd_apply_shift,
      map_add, map_sub, correction, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, ← mul_smul]
    have key : ∀ (k : G) (f : G ⧸ H → ℤ), ∑ q, (f (k • q) - f q) = 0 := fun k f => by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (MulAction.toPerm k) f
    have e1 := key h fun q => (B q.out).toAdd
    have e2 := key h fun q => (A q.out).toAdd - (A (g • q).out).toAdd
    have e3 := key h fun q => ((A (g • q).out).toAdd - (A q.out).toAdd) * (B q.out).toAdd
    have e4 := key g fun q => (A q.out).toAdd
    simp only [← mul_smul] at e2 e3
    rw [Finset.sum_sub_distrib, sub_eq_zero] at e1 e2 e3 e4
    simp only [mul_add, add_mul, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at e1 e2 e3 ⊢
    linear_combination (-((A g).toAdd * n)) * e1 + ((B h).toAdd * n) * e2 + n * e3 -
      ((B h).toAdd * n) * e4

/-- If two homomorphisms to the integers have a product that is not zero on a two-cycle, so have
their restrictions to a subgroup of finite index. -/
theorem exists_cycle_homPairing_ne_zero {A B : G →* Multiplicative ℤ}
    (z : cycles₂ (Rep.trivial ℤ G ℤ)) (hz : homPairing A B z.1 ≠ 0) :
    ∃ z' : cycles₂ (Rep.trivial ℤ H ℤ),
      homPairing (A.comp H.subtype) (B.comp H.subtype) z'.1 ≠ 0 := by
  have hd : d₂₁ (Rep.trivial ℤ G ℤ) z.1 = 0 := z.2
  refine ⟨⟨chainTwo H z.1, ?_⟩, ?_⟩
  · show d₂₁ (Rep.trivial ℤ H ℤ) (chainTwo H z.1) = 0
    rw [d₂₁_chainTwo, hd, map_zero]
  · rw [homPairing_chainTwo, hd, map_zero, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hz

end GarsideBaxter.HigherTeichmuller
