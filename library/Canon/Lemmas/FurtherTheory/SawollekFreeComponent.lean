/-
The determinant in Sawollek's formula beside a component without classical crossings.
-/
import Canon.Lemmas.FurtherTheory.SawollekDomain

/-!
# Components without classical crossings in Sawollek's formula

The determinant `det (M - P)` does not see a split sum with a diagram without classical
crossings, and it is zero as soon as one split component is a curled circle.  A circle and a
curled circle are one virtual link, so only the value zero on diagrams with a component without
classical crossings is compatible with invariance.

## Main results

* `FurtherTheory.Sawollek.det_splitUnion_of_numClassical_eq_zero`: the determinant forgets them.
* `FurtherTheory.Sawollek.det_splitUnion_kinkPositive`: with a curled circle it is zero.
* `FurtherTheory.Sawollek.eq_zero_of_invariant_of_crossingFree`: the forced value.
-/

open Matrix Diagram Virtual Virtual.Witnesses

namespace FurtherTheory.Sawollek

variable {R : Type*} [CommRing R] (x y : Rˣ) (X : OrientedDiagram)

/-- Without classical crossings the matrix `M - P` is empty. -/
theorem det_of_numClassical_eq_zero {Y : OrientedDiagram} (hY : Y.numClassical = 0) :
    (Y.blockMatrix x y - Y.joinMatrix (R := R)).det = 1 := by
  have : IsEmpty Y.ClassicalCrossing := ⟨fun c => by
    have h := Finset.card_eq_zero.1 hY
    exact (Finset.eq_empty_iff_forall_notMem.1 h c.1) (by simpa using c.2)⟩
  exact det_isEmpty

/-- The determinant ignores a split sum with a diagram without classical crossings. -/
theorem det_splitUnion_of_numClassical_eq_zero {Y : OrientedDiagram} (hY : Y.numClassical = 0) :
    ((splitUnion X Y).blockMatrix x y - (splitUnion X Y).joinMatrix (R := R)).det =
      (X.blockMatrix x y - X.joinMatrix (R := R)).det := by
  rw [det_splitUnion, det_of_numClassical_eq_zero x y hY, mul_one]

/-- The determinant of a curled circle is zero. -/
theorem det_kinkPositive :
    (kinkPositive.blockMatrix x y - kinkPositive.joinMatrix (R := R)).det = 0 := by
  have h := sawollekPolynomial_eq_zero_of_isClassical kinkPositive x y
    ⟨kinkPositive, .refl _, by decide +kernel⟩
  rw [OrientedDiagram.sawollekPolynomial, if_pos (by decide +kernel)] at h
  exact (Units.isUnit _).mul_right_eq_zero.1 h

/-- Beside a curled circle the determinant is zero. -/
theorem det_splitUnion_kinkPositive :
    ((splitUnion X kinkPositive).blockMatrix x y -
      (splitUnion X kinkPositive).joinMatrix (R := R)).det = 0 := by
  rw [det_splitUnion, det_kinkPositive, mul_zero]

/-- A diagram with a component that meets no classical crossing has a component. -/
theorem numComponentsB_pos_of_crossingFree (hm : X.numCrossingFreeComponents ≠ 0) :
    0 < X.code.numComponentsB := by
  rw [← Arrow.componentCount_diagramCode_pos, Arrow.componentCount,
    ← Alexander.numCrossingFreeComponents_eq]
  omega

/-- A function that is an invariant up to powers of `x` and is `(-1) ^ w det (M - P)` where every
component meets a classical crossing is zero on every diagram with a component that meets
none. -/
theorem eq_zero_of_invariant_of_crossingFree (F : OrientedDiagram → R)
    (hinv : ∀ X Y : OrientedDiagram, X.Equivalent Y → ∃ k : ℤ, F Y = ((x ^ k : Rˣ) : R) * F X)
    (hformula : ∀ X : OrientedDiagram, X.numCrossingFreeComponents = 0 → 0 < X.numClassical →
      F X = (((-1 : Rˣ) ^ X.writhe : Rˣ) : R) * (X.blockMatrix x y - X.joinMatrix).det)
    (hm : X.numCrossingFreeComponents ≠ 0) : F X = 0 := by
  obtain ⟨k, hk⟩ := eq_sawollekPolynomial_of_invariant x y F hinv hformula X
    (numComponentsB_pos_of_crossingFree X hm)
  rw [hk, OrientedDiagram.sawollekPolynomial, if_neg fun h => hm h.1, mul_zero]

end FurtherTheory.Sawollek
