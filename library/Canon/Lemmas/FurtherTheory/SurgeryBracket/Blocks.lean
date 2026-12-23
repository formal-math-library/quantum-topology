/-
Alternating sums over the subsets of a union of blocks.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

/-!
# Inclusion and exclusion over blocks

## Main results

* `FurtherTheory.SurgeryBracket.sum_neg_one_pow_blocks`
-/

namespace FurtherTheory.SurgeryBracket

/-- **Inclusion and exclusion over blocks**: the alternating sum over the subsets of a union of
non-empty blocks of a function of the blocks inside is the one over the sets of blocks, up to the
sign of the difference of the two numbers. -/
theorem sum_neg_one_pow_blocks {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (F : Finset ι → V) :
    ∑ p : Finset (Σ i, α i), (-1 : R) ^ p.card • F (Finset.univ.filter fun i => ∀ a, ⟨i, a⟩ ∈ p) =
      (-1 : R) ^ (Fintype.card (Σ i, α i) + Fintype.card ι) •
        ∑ r : Finset ι, (-1 : R) ^ r.card • F r := by
  classical
  let e : (∀ i, Finset (α i)) → Finset (Σ i, α i) := fun q => Finset.univ.sigma q
  have he : Function.Bijective e := by
    refine ⟨fun q q' h => funext fun i => Finset.ext fun a => ?_, fun p =>
      ⟨fun i => Finset.univ.filter fun a => ⟨i, a⟩ ∈ p, ?_⟩⟩
    · have : (⟨i, a⟩ : Σ i, α i) ∈ e q ↔ ⟨i, a⟩ ∈ e q' := by rw [h]
      simpa [e] using this
    · ext ⟨i, a⟩
      simp [e]
  have hone : ∀ (i : ι) (r : Finset ι), ∑ t : Finset (α i),
      (if i ∈ r ↔ t = Finset.univ then (-1 : R) ^ t.card else 0) =
        (-1) ^ Fintype.card (α i) * if i ∈ r then 1 else -1 := by
    intro i r
    have h0 : ∑ t : Finset (α i), (-1 : R) ^ t.card = 0 := by
      have := Finset.sum_powerset_neg_one_pow_card_of_nonempty
        (Finset.univ_nonempty (α := α i))
      rw [Finset.powerset_univ] at this
      exact_mod_cast congrArg (Int.cast : ℤ → R) this
    by_cases hi : i ∈ r
    · simp [hi]
    · have : ∀ t : Finset (α i), (if i ∈ r ↔ t = Finset.univ then (-1 : R) ^ t.card else 0) =
          (-1) ^ t.card - if t = Finset.univ then (-1) ^ Fintype.card (α i) else 0 := fun t => by
        by_cases ht : t = Finset.univ <;> simp [hi, ht]
      rw [Finset.sum_congr rfl fun t _ => this t, Finset.sum_sub_distrib, h0]
      simp [hi]
  have hcoeff : ∀ r : Finset ι, ∑ q : ∀ i, Finset (α i),
      (if r = Finset.univ.filter fun i => q i = Finset.univ then (-1 : R) ^ (e q).card else 0) =
        (-1) ^ (Fintype.card (Σ i, α i) + Fintype.card ι) * (-1) ^ r.card := by
    intro r
    have hq : ∀ q : ∀ i, Finset (α i),
        (if r = Finset.univ.filter fun i => q i = Finset.univ then (-1 : R) ^ (e q).card else 0) =
          ∏ i, if i ∈ r ↔ q i = Finset.univ then (-1 : R) ^ (q i).card else 0 := fun q => by
      rw [Fintype.prod_ite_zero, Finset.card_sigma, Finset.prod_pow_eq_pow_sum]
      exact if_congr (by simp [Finset.ext_iff]) rfl rfl
    have hs : ∀ i, (if i ∈ r then (1 : R) else -1) = -1 * if i ∈ r then -1 else 1 := fun i => by
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun q _ => hq q, ← Fintype.prod_sum fun i (t : Finset (α i)) =>
      if i ∈ r ↔ t = Finset.univ then (-1 : R) ^ t.card else 0,
      Finset.prod_congr rfl fun i _ => hone i r, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finset.prod_congr rfl fun i _ => hs i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Fintype.card_sigma, pow_add, mul_assoc]
    rfl
  rw [← (Equiv.ofBijective e he).sum_comp, Finset.smul_sum]
  simp only [smul_smul, ← hcoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [e, ite_smul, Finset.eq_univ_iff_forall]

end FurtherTheory.SurgeryBracket
