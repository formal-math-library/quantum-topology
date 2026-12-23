/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PairFunctions
import Canon.Lemmas.KTheory.Spinors.DirectSum

/-!
# The Thom class of a direct sum

The Thom class of the spinors of a direct sum is the exterior product of the Thom classes of the
summands.

## Main results

* `KTheory.SpinorModule.isProduct_thomClass`: the Thom class of a direct sum.
-/

namespace KTheory.SpinorModule

variable {G V W : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [MulAction G W] {q : V → ℝ} {r : W → ℝ} (S : SpinorModule G V q) (T : SpinorModule G W r)
  [T2Space V] [T2Space W]

/-- **The Thom class of a direct sum** is the exterior product of the Thom classes. -/
theorem isProduct_thomClass [ContinuousSMul G V] [ContinuousSMul G W] [LocallyCompactSpace V]
    [LocallyCompactSpace W] :
    (trivialPairing G V W).IsProduct S.thomClass T.thomClass (S.prod T).thomClass := by
  refine isProduct_of_collapseCurry S.augmentation_thomClass_eq_zero
    T.augmentation_thomClass_eq_zero ?_
  rw [S.map_thomClass, T.map_thomClass, (S.prod T).map_thomClass, symbolClass_prod]
  exact S.isProperSymbol.map_symbolClass_sum T.isProperSymbol _ _ _ _

end KTheory.SpinorModule
