import Canon.Lemmas.Khovanov.BatsonSeedDeformed
import Canon.Lemmas.Khovanov.DeformedCrossingChange

/-!
# The saddles read backwards

The algebra of a circle pairs its basis elements `1` and `x` with one another. For this pairing the
reversed edges of the cube of smoothings are the adjoints of its edges. A change of a crossing
between components whose weights differ by a unit gives an isomorphic deformed complex.

## Main results

* `KhovanovB.sum_reverseEdgeMap_mul`: a reversed edge is the adjoint of the edge.
* `KhovanovB.exists_linearEquiv_batsonSeedDifferential_crossingChange`
-/

namespace KhovanovB

open Diagram

variable {R : Type*} [CommRing R] {D : PD}

/-- Exchanging the labels `1` and `x` of all circles permutes the enhanced states. -/
theorem sum_exchange_labels (F : EnhancedState D → R) :
    ∑ x : EnhancedState D, F ⟨x.state, fun C => !x.label C⟩ = ∑ x, F x :=
  Equiv.sum_comp (Function.Involutive.toPerm
    (fun x : EnhancedState D => ⟨x.state, fun C => !x.label C⟩) fun x => by simp) F

/-- **A reversed edge is the adjoint of the edge** for the pairing in which the labels `1` and `x` of
a circle are dual to one another. -/
theorem sum_reverseEdgeMap_mul (c : D.Crossing) (f g : EnhancedState D → R) :
    ∑ x : EnhancedState D, reverseEdgeMap R D c f x * g ⟨x.state, fun C => !x.label C⟩ =
      ∑ x : EnhancedState D, f x * Matrix.vecMulLinear (Matrix.of fun x y =>
        ((edgeSign x.state c * edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : R)) g
          ⟨x.state, fun C => !x.label C⟩ := by
  simp only [reverseEdgeMap, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sum_exchange_labels fun y => f x * (g y * _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [edgeIncidence_reverse_eq_flipLabels, mul_assoc, mul_comm (g _)]

/-- The sum of all reversed edges is the adjoint of Khovanov's differential. -/
theorem sum_sum_reverseEdgeMap_mul (f g : EnhancedState D → R) :
    ∑ x : EnhancedState D, (∑ c, reverseEdgeMap R D c f x) * g ⟨x.state, fun C => !x.label C⟩ =
      ∑ x : EnhancedState D, f x * differential R D g ⟨x.state, fun C => !x.label C⟩ := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sum_reverseEdgeMap_mul, differential, Matrix.vecMulLinear_apply, Matrix.vecMul,
    dotProduct, Matrix.of_apply, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- **A crossing change** between components whose weights differ by a unit gives an isomorphic
deformed complex, the sign of the crossing being reversed. -/
theorem exists_linearEquiv_batsonSeedDifferential_crossingChange (i : D.Crossing)
    (s : D.Crossing → ℤˣ) (w : D.Component → R)
    (h : IsUnit (w (D.overComponent i) - w (D.underComponent i))) :
    ∃ φ : (EnhancedState D → R) ≃ₗ[R] (EnhancedState (D.crossingChange i) → R), ∀ f,
      φ (batsonSeedDifferential R D s w f) = batsonSeedDifferential R (D.crossingChange i)
        (Function.update s i (-s i)) w (φ f) := by
  have hu : IsUnit (batsonSeedWeight s w i) :=
    ((s i).isUnit.map (Int.castRingHom R)).mul h
  have hw : batsonSeedWeight (D := D.crossingChange i) (Function.update s i (-s i)) w =
      batsonSeedWeight s w := funext (D.weight_crossingChange i s w)
  have h₁ := batsonSeedDifferential_eq_deformedMatrix (R := R) D.isPlanar s w
  have h₂ := batsonSeedDifferential_eq_deformedMatrix (R := R) (D.crossingChange i).isPlanar
    (Function.update s i (-s i)) w
  rw [hw] at h₂
  exact ⟨changeChains D i hu, fun f => (congrArg (changeChains D i hu)
    (LinearMap.congr_fun h₁ f)).trans ((changeChains_vecMul D i hu f).trans
      (LinearMap.congr_fun h₂ _).symm)⟩

end KhovanovB
