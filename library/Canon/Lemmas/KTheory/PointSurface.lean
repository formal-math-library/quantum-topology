/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PlaneSpinors
import Canon.Lemmas.KTheory.PointRank
import Canon.Lemmas.KTheory.PointScalarClasses

/-!
# The Thom class of the zero space

The spinors of the zero space have dimension one, so their Thom class has rank one.

## Main results

* `KTheory.ConjugationTwisting.rankAt_thomClass_zeroSpinors`: the rank of the Thom class.
-/

namespace KTheory.ConjugationTwisting

open CompactOperatorBundle

/-- The spinors of dimension zero have Thom class of rank one. -/
theorem rankAt_thomClass_zeroSpinors {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V] [Subsingleton V]
    {q : V → ℝ} (hq : ∀ v, q v = 0) (r : (trivialProjectiveRep K ℂ).Frames V) :
    (trivialTwisting K V ℂ).rankAt r (zeroSpinors (G := K) hq).thomClass = 1 := by
  rw [SpinorModule.thomClass_eq_oneClass _ rfl (fun _ => rfl) rfl (isSection_one _)]
  exact rankAt_oneClass_eq_one _ r _

end KTheory.ConjugationTwisting
