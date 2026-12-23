/-
The invariant signatures of the square of the triangulated Fermat surface.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.CyclicSurface.Signature
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Signature.FixedPart
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# The invariant signatures of the square of the Fermat surface

The reflection in the classes fixed by a subgroup has the values `-1` at the characters killing
the subgroup and `1` at the others.  So the signature on these classes sums the products of
eigen-signatures over such characters; for the weights `(1, 2)` these are the sawtooth sums.
-/

open Set Function AlgebraicTopology Finset
open scoped unitInterval

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface

open CyclicSurface _root_.Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N]

variable [Fact (1 < N)]

omit [Fact (1 < N)] in
/-- The unit weight has all values one. -/
theorem characterValue_one (t : ZMod N) :
    characterValue (1 : MonoidAlgebra ℚ (Multiplicative (ZMod N))) t = 1 := by
  classical
  simp [characterValue, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    apply_ite (Rat.cast : ℚ → ℝ), ite_mul]

omit [Fact (1 < N)] in
open Classical in
/-- The values of the reflection in the classes fixed by a subgroup. -/
theorem characterValue_subgroupReflection (H : Subgroup (Multiplicative (ZMod N))) [Fintype H]
    (t : ZMod N) :
    characterValue (MonoidAlgebra.subgroupReflection H) t =
      if ∀ h ∈ H, t * h.toAdd = 0 then -1 else 1 := by
  have hval : characterValue (MonoidAlgebra.subgroupReflection H) t = 1 -
      2 * ((Nat.card H : ℝ)⁻¹ *
        (∑ h : H, ZMod.stdAddChar (t * Multiplicative.toAdd
          (h : Multiplicative (ZMod N)))).re) := by
    simp only [characterValue, MonoidAlgebra.subgroupReflection, MonoidAlgebra.subgroupAverage,
      MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, sub_mul,
      Finset.sum_sub_distrib, Complex.re_sum, Finset.mul_sum, Finset.sum_mul, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [toAdd_one, mul_zero, AddChar.map_zero_eq_one, Complex.one_re]
    rw [Finset.sum_comm]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun h _ => ?_)
    rw [Finset.sum_eq_single (h : Multiplicative (ZMod N))
      (fun g _ hg => by simp [hg.symm]) (fun hh => absurd (Finset.mem_univ _) hh)]
    simp [mul_assoc]
  rw [hval]
  split_ifs with ht
  · have h1 : ∀ h : H, ZMod.stdAddChar
        (t * Multiplicative.toAdd (h : Multiplicative (ZMod N))) = 1 := fun h => by
      rw [ht _ h.2, AddChar.map_zero_eq_one]
    simp [h1]
    norm_num
  · obtain ⟨a, ha, hat⟩ : ∃ a ∈ H, t * Multiplicative.toAdd a ≠ 0 := by
      by_contra h
      exact ht fun a ha => not_not.1 fun e => h ⟨a, ha, e⟩
    have hne : ZMod.stdAddChar (t * Multiplicative.toAdd a) ≠ 1 := fun e =>
      hat (ZMod.injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm))
    have he : ZMod.stdAddChar (t * Multiplicative.toAdd a) *
        (∑ h : H, ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N)))) =
        ∑ h : H, ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N))) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft ⟨a, ha⟩) _ _ fun h => by
        rw [← AddChar.map_add_eq_mul, ← mul_add]
        rfl
    have hS : (∑ h : H,
        ZMod.stdAddChar (t * Multiplicative.toAdd (h : Multiplicative (ZMod N)))) = 0 := by
      by_contra h
      exact hne ((mul_eq_right₀ h).1 he)
    rw [hS]
    simp

end FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface
