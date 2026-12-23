/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.NonUnitalMap

/-!
# The rank of a Thom class

The graph projection of Clifford multiplication is the projection on the odd spinors at infinity,
so their difference, the Thom class, has rank zero.

## Main results

* `KTheory.SpinorModule.augmentation_thomClass_eq_zero`: a Thom class has rank zero.
-/

noncomputable section

namespace KTheory

open CompactOperatorBundle in
/-- A Thom class has rank zero. -/
theorem SpinorModule.augmentation_thomClass_eq_zero {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    {q : V → ℝ} (S : SpinorModule G V q) :
    (trivialTwisting G V ℂ).augmentation S.thomClass = 0 := by
  have h : S.graphIdempotent.map (Unitization.fstHom ℂ _) (trivialTwisting G V ℂ).fstHom_action =
      S.oddIdempotent.map (Unitization.fstHom ℂ _) (trivialTwisting G V ℂ).fstHom_action := by
    simp only [EquivariantIdempotent.map, graphIdempotent, oddIdempotent]
    congr 1
    rw [S.graphMatrix_map_fst]
    ext i j
    simp
  rw [thomClass, map_sub, augmentation, equivariantK0.map_of, equivariantK0.map_of, h, sub_self]

end KTheory

end
