/-
The Killing form on the coroots of a Lie algebra with Chevalley generators.
-/
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.Lie.NormalisedForm
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Killing

/-!
# The Killing form on the coroots

Let `L` be a Lie algebra of finite dimension over a field of characteristic zero with Chevalley
generators `b : LieAlgebra.Basis ι H`.  The Lie algebra is the direct sum of the weight spaces
`b.weightSpace β`, on which `ad h_j` acts by the integer `β(h_j) = ∑ i, β i * A i j`, so the
Killing form of two coroots is a sum over the weights.

## Main results

* `LieAlgebra.Basis.killingForm_h_h_eq_sum`: `κ(h_j, h_l) = ∑ β, β(h_j) β(h_l) dim L_β`.
* `LieAlgebra.Basis.killingForm_h_h_ne_zero`: `κ(h_j, h_j) ≠ 0`.
-/

namespace LieAlgebra.Basis

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H)

/-- The Killing form on the coroots as a sum over the weights: `κ(h_j, h_l)` is the sum of
`β(h_j) β(h_l) dim L_β` over the weights `β` with `L_β ≠ 0`. -/
theorem killingForm_h_h_eq_sum [DecidableEq (ι → ℤ)] (j l : ι) :
    killingForm K L (b.h j) (b.h l) =
      ∑ β ∈ b.finite_setOf_weightSpace_ne_bot.toFinset,
        ((∑ i, β i * b.A i j : ℤ) : K) * ((∑ i, β i * b.A i l : ℤ) : K) *
          (Module.finrank K (b.weightSpace β) : K) := by
  have hint : DirectSum.IsInternal b.weightSpace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top b.iSupIndep_weightSpace
      b.iSup_weightSpace
  have hf : ∀ β : ι → ℤ, Set.MapsTo (LieAlgebra.ad K L (b.h j) ∘ₗ LieAlgebra.ad K L (b.h l))
      (b.weightSpace β) (b.weightSpace β) := by
    intro β x hx
    rw [LinearMap.comp_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hx l, lie_smul, hx j]
    exact zsmul_mem (zsmul_mem hx _) _
  rw [killingForm_apply_apply,
    LinearMap.trace_eq_sum_trace_restrict' hint b.finite_setOf_weightSpace_ne_bot hf]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hr : (LieAlgebra.ad K L (b.h j) ∘ₗ LieAlgebra.ad K L (b.h l)).restrict (hf β) =
      (((∑ i, β i * b.A i j : ℤ) : K) * ((∑ i, β i * b.A i l : ℤ) : K)) •
        (LinearMap.id : b.weightSpace β →ₗ[K] b.weightSpace β) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change ⁅b.h j, ⁅b.h l, (x : L)⁆⁆ =
      (((∑ i, β i * b.A i j : ℤ) : K) * ((∑ i, β i * b.A i l : ℤ) : K)) • (x : L)
    rw [x.2 l, lie_smul, x.2 j, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
      smul_comm]
  rw [hr, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- **The Killing form on a coroot is not zero**, for Chevalley generators of a Lie algebra of
finite dimension over a field of characteristic zero: `κ(h_j, h_j)` is a sum of squares of
integers, one of which is `2`. -/
theorem killingForm_h_h_ne_zero (j : ι) : killingForm K L (b.h j) (b.h j) ≠ 0 := by
  classical
  rw [b.killingForm_h_h_eq_sum j j]
  have hA : b.A j j = 2 := by
    have := b.cast_A_diag (K := K) j
    exact_mod_cast this
  have hmem : (Pi.single j 1 : ι → ℤ) ∈ b.finite_setOf_weightSpace_ne_bot.toFinset := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Ne, Submodule.eq_bot_iff]
    intro h0
    exact (b.sl2 j).e_ne_zero (h0 _ (b.e_mem_weightSpace j))
  have hpos : 0 < Module.finrank K (b.weightSpace (Pi.single j 1)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨b.e j, b.e_mem_weightSpace j⟩, fun h0 =>
      (b.sl2 j).e_ne_zero (congrArg Subtype.val h0)⟩
  have hcast : (∑ β ∈ b.finite_setOf_weightSpace_ne_bot.toFinset,
        ((∑ i, β i * b.A i j : ℤ) : K) * ((∑ i, β i * b.A i j : ℤ) : K) *
          (Module.finrank K (b.weightSpace β) : K)) =
      ((∑ β ∈ b.finite_setOf_weightSpace_ne_bot.toFinset,
        (∑ i, β i * b.A i j) * (∑ i, β i * b.A i j) *
          (Module.finrank K (b.weightSpace β) : ℤ) : ℤ) : K) := by
    push_cast
    rfl
  rw [hcast, Int.cast_ne_zero]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun β : ι → ℤ =>
    (∑ i, β i * b.A i j) * (∑ i, β i * b.A i j) * (Module.finrank K (b.weightSpace β) : ℤ))
    (fun β _ => mul_nonneg (mul_self_nonneg _) (Int.natCast_nonneg _)) hmem))
  have hs : ∑ i, (Pi.single j 1 : ι → ℤ) i * b.A i j = 2 := by
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [Pi.single_eq_of_ne hij, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, one_mul, hA]
  rw [hs]
  positivity

end LieAlgebra.Basis
