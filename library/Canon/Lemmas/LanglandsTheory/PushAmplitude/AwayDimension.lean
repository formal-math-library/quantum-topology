import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Integral

/-!
# The dimension of a basic open

A non-empty basic open of an affine variety has the dimension of the variety, as it has the same
field of functions.

See more: Stacks Project, Tag 00OY.

## Main result

* `LanglandsTheory.ringKrullDim_away`: the dimension.
-/

universe u

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- A non-empty basic open of an affine domain has its dimension. -/
theorem ringKrullDim_away (A : Type u) [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {g : A} (hg : g ≠ 0) :
    ringKrullDim (Localization.Away g) = ringKrullDim A := by
  have hle : Submonoid.powers g ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg
  have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hle
  have : FaithfulSMul A (Localization.Away g) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ hle)
  have : Algebra.FiniteType k (Localization.Away g) :=
    (inferInstance : Algebra.FiniteType k A).trans inferInstance
  have : Algebra.IsAlgebraic A (Localization.Away g) :=
    IsLocalization.isAlgebraic (Localization.Away g) (Submonoid.powers g)
  obtain ⟨n, hn, hdim⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  rw [hdim]
  refine Algebra.FiniteType.ringKrullDim_eq_of_trdeg_eq k ?_
  rw [← trdeg_add_eq k A (A := Localization.Away g), hn, trdeg_eq_zero (R := A), add_zero]

end LanglandsTheory

end
