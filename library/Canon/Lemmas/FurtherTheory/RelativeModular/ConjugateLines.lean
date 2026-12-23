/-
Complex lines on which the complex numbers act by their conjugates.
-/
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.Lemmas.TensorCat.PointedLinear
import Mathlib.Analysis.Complex.Basic

/-!
# Complex lines with conjugate scalars

The complex lines indexed by the integers form a monoidal category over the complex numbers. Let the
complex numbers act on the lines whose degree is not zero by their conjugates. The category remains
linear, the endomorphisms of the unit object remain the complex numbers, but these no longer act by
the tensor product.

## Main definitions

* `Supplements.SemisimpleClass.conjugateLinear`: the action by conjugates.
-/

namespace Supplements.SemisimpleClass

open CategoryTheory

/-- The complex lines indexed by the integers. -/
abbrev ComplexLine : Type := TensorCat.Pointed (TensorCat.trivialBicharacter ℤ ℂ)

/-- The identity of the complex numbers for `n = 0` and their conjugation for other `n`. -/
noncomputable def conj (n : ℤ) : ℂ →+* ℂ := if n = 0 then RingHom.id ℂ else starRingEnd ℂ

/-- The complex numbers act on the complex lines indexed by the integers, by their conjugates on
those whose degree is not zero. -/
noncomputable abbrev conjugateLinear : Linear ℂ ComplexLine where
  homModule V W := Module.compHom (V ⟶ W) (conj V.deg)
  smul_comp X Y Z r f g := by
    change (conj X.deg r • f) ≫ g = conj X.deg r • f ≫ g
    exact Linear.smul_comp X Y Z _ f g
  comp_smul X Y Z f r g := by
    change f ≫ (conj Y.deg r • g) = conj X.deg r • f ≫ g
    by_cases h : X.deg = Y.deg
    · rw [h]
      exact Linear.comp_smul X Y Z f _ g
    · rw [TensorCat.Pointed.eq_zero_of_deg_ne f h]
      simp

end Supplements.SemisimpleClass
