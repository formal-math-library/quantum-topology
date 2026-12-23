import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# The reduced quotient of the ground algebra

* `LanglandsStatement.reducedGroundEquiv`: it is the ground field.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable (k : Type u) [Field k] [CharZero k]

/-- The reduced quotient of `π₀` of the ground algebra. -/
abbrev reducedGround : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _
    (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)) : ComposableArrows _ 0).left

/-- It is the ground field. -/
def reducedGroundEquiv : k ≃ₐ[k] reducedGround k :=
  ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
    (AlgEquiv.quotientBot k k)).symm.trans
      ((nilradicalQuotientEquiv (zeroHomologyGroundEquiv k).symm).trans
        (reducedPiZeroEquiv (algebraVertex (groundSemifree k))))

instance : Nontrivial (reducedGround k) :=
  (reducedGroundEquiv k).injective.nontrivial

/-- Two is a unit in it. -/
theorem isUnit_two_reducedGround : IsUnit (2 : reducedGround k) := by
  have h := (IsUnit.mk0 (2 : k) two_ne_zero).map (algebraMap k (reducedGround k))
  rwa [map_ofNat] at h

end LanglandsStatement

end
