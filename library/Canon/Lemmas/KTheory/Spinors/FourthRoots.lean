/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FiniteGroup
import Canon.Lemmas.KTheory.Spinors.SizeOne
import Mathlib.Analysis.Complex.Circle

/-!
# The group of the fourth roots of unity

The fourth roots of unity are a finite group of unitary matrices of size one, with a representation
that is not isomorphic to its dual.

## Main definitions

* `KTheory.FourthRoots`: the group.
* `KTheory.FourthRoots.toCircle`: its inclusion in the circle.
-/

noncomputable section

open KTheory.ConjugationTwisting

namespace KTheory

/-- The group of the fourth roots of unity, as matrices of size one. -/
def FourthRoots : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) :=
  Subgroup.zpowers ⟨Complex.I • 1, by simp [Matrix.mem_unitaryGroup_iff, smul_smul]⟩

namespace FourthRoots

/-- The imaginary unit. -/
def root : FourthRoots :=
  ⟨_, Subgroup.mem_zpowers _⟩

instance : Finite FourthRoots :=
  IsOfFinOrder.finite_zpowers
    (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, Subtype.ext (by simp [smul_pow])⟩)

instance : Subsingleton (AdjointSpace FourthRoots) :=
  QuantisationTheory.SurfaceCorrespondence.subsingleton_adjointSpace_of_finite

/-- The inclusion of the fourth roots of unity in the circle. -/
def toCircle : FourthRoots →* Circle where
  toFun g := ⟨(toMatrix FourthRoots g).det, mem_sphere_zero_iff_norm.2
    (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary g.1.2))⟩
  map_one' := Subtype.ext Matrix.det_one
  map_mul' _ _ := Subtype.ext (Matrix.det_mul _ _)

theorem toCircle_root : (toCircle root : ℂ) = Complex.I :=
  (Matrix.det_fin_one _).trans (by simp [root, toMatrix])

/-- The trace of the spinors, the odd ones with the opposite sign. -/
theorem sum_discreteOrientation (g : FourthRoots) :
    ∑ i, (if (Spinors.discreteOrientation (G := FourthRoots)).lie.even i then
      (Spinors.discreteOrientation (G := FourthRoots)).lie.rep g i i
      else -(Spinors.discreteOrientation (G := FourthRoots)).lie.rep g i i) = 1 :=
  Fintype.sum_unique (ι := Fin 1) _

end FourthRoots

end KTheory

end
