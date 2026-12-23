import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Points
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# The dimension of a point and of its fibre

For schemes locally of finite type over a field, the dimension of a point is the sum of the
dimension of its image under a morphism and of its dimension in the fibre.

## Main results

* `pointDim_apply_eq`: immersions keep dimensions.
* `pointDim_eq_add`: dimensions add up along a morphism.
* `pointDim_apply_eq_of_locallyQuasiFinite`: quasi-finite morphisms keep dimensions.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X Y Z : Scheme.{u}} {k : Type u} [Field k]

/-- An immersion keeps the dimension of a point. -/
theorem pointDim_apply_eq (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (i : Z ⟶ X)
    [LocallyOfFiniteType i] [SurjectiveOnStalks i] (z : Z) : pointDim (i z) = pointDim z := by
  obtain ⟨n, hn, h⟩ := exists_trdegAt_eq_and_pointDim_eq f i z
  rw [trdegAt_eq_zero] at hn
  rw [h, Nat.cast_eq_zero.1 hn.symm, add_zero]

/-- The transcendence degree at a point can be computed in the fibre. -/
theorem trdegAt_fiber (g : Y ⟶ X) (x : X) (z : g.fiber x) :
    trdegAt g (g.fiberι x z) = trdegAt (g.fiberToSpecResidueField x) z := by
  have h := trdegAt_comp (g.fiberι x) g z
  rw [g.fiber_fac, trdegAt_comp, trdegAt_eq_zero (g.fiberι x), add_zero,
    trdegAt_eq_zero (X.fromSpecResidueField x), zero_add] at h
  exact h.symm

/-- **Dimensions add up**: the dimension of a point is the sum of the dimension of its image and of
its dimension in the fibre. -/
theorem pointDim_eq_add (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (g : Y ⟶ X)
    [LocallyOfFiniteType g] (y : Y) : pointDim y = pointDim (g y) + pointDim (g.asFiber y) := by
  obtain ⟨n, hn, h⟩ := exists_trdegAt_eq_and_pointDim_eq f g y
  have : LocallyOfFiniteType (g.fiberToSpecResidueField (g y)) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd g (X.fromSpecResidueField (g y))))
  have h' := trdegAt_fiber g (g y) (g.asFiber y)
  rw [g.fiberι_asFiber, hn, trdegAt_eq_pointDim (k := X.residueField (g y))] at h'
  rw [h, Nat.cast_injective h']

/-- The image of a point has no larger dimension. -/
theorem pointDim_apply_le (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (g : Y ⟶ X)
    [LocallyOfFiniteType g] (y : Y) : pointDim (g y) ≤ pointDim y :=
  (pointDim_eq_add f g y).symm ▸ Nat.le_add_right _ _

/-- **Quasi-finite morphisms** keep the dimension of a point. -/
theorem pointDim_apply_eq_of_locallyQuasiFinite (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (g : Y ⟶ X) [LocallyOfFiniteType g] [LocallyQuasiFinite g] (y : Y) :
    pointDim (g y) = pointDim y := by
  rw [pointDim_eq_add f g y, pointDim_eq_zero (g.asFiber y), add_zero]

end ComparisonTheorems.GeometricCanonicalBasis
