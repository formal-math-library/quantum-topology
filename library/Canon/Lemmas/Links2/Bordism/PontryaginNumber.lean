import Canon.Lemmas.Links2.ProjectionConnection.TangentForm
import Canon.Published2.Bordism.PontryaginNumber

/-!
# The first Pontryagin number is a bordism invariant

## Main results

* `Published2.Bordism.pontryaginNumber_eq_integral`: the number does not depend on the realisation
  of the tangent bundle as a direct summand of a trivial bundle.
* `Published2.Bordism.pontryaginNumber_sum`: it is additive for disjoint unions.
* `Published2.Bordism.pontryaginNumber_eq_of_bordism`: it is the same for cobordant manifolds.
-/

open scoped Manifold

namespace Published2.Bordism

open ProjectionConnection

/-- The first Pontryagin number in terms of the coordinates of the tangent bundle. -/
theorem pontryaginNumber_eq_pontryaginIntegral (M : BordismB.ClosedOrientedManifold 4) :
    pontryaginNumber M = BordismB.pontryaginIntegral M :=
  integral_pontryaginForm M _

/-- The first Pontryagin number is the integral of the first Pontryagin form for every realisation
of the tangent bundle as a direct summand of a trivial bundle. -/
theorem pontryaginNumber_eq_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (M : BordismB.ClosedOrientedManifold 4)
    (S : Summand (𝓡 4) (EuclideanSpace ℝ (Fin 4)) (TangentSpace (𝓡 4) (M := M.carrier)) W) :
    pontryaginNumber M = Manifold.integral (𝓡 4) M.orientation (pontryaginForm S) :=
  (pontryaginNumber_eq_pontryaginIntegral M).trans (integral_pontryaginForm M S).symm

/-- The first Pontryagin number is additive for disjoint unions. -/
theorem pontryaginNumber_sum (M N : BordismB.ClosedOrientedManifold 4) :
    pontryaginNumber (M.sum N) = pontryaginNumber M + pontryaginNumber N := by
  simp only [pontryaginNumber_eq_pontryaginIntegral, BordismB.pontryaginIntegral_sum]

/-- Cobordant manifolds have the same first Pontryagin number. -/
theorem pontryaginNumber_eq_of_bordism {M N : BordismB.ClosedOrientedManifold 4}
    (h : Nonempty (BordismB M N)) : pontryaginNumber M = pontryaginNumber N := by
  simpa only [pontryaginNumber_eq_pontryaginIntegral] using
    h.elim BordismB.pontryaginIntegral_eq_of_bordism

end Published2.Bordism
