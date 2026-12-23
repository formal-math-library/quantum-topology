import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap
import Canon.Published2.LocalCoefficients.Cochains

/-!
# The coboundary of cochains with coefficients in a system of rank one

A system of local coefficients of rank one is given by a unit for each singular edge. The coboundary
`Canon.EdgeTwist.coboundary` of functions on the singular simplices multiplies the value on the
first face by the unit of the edge from the vertex `0` to the vertex `1`. This is the coboundary of
the cochains with coefficients in the inverse system, which is the dual one.

## Main results

* `Published2.Links.LocalCoefficients.coboundary_eq`: the coboundaries agree.
-/

open CategoryTheory Canon

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- The value of a coboundary on a singular simplex. -/
theorem coboundary_apply (L : LocalSystem R X) {n : ℕ} (c : Cochain L n)
    (σ : C(stdSimplex ℝ (Fin (n + 2)), X)) :
    coboundary L n c σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      transport L σ (simplexMap i.succAbove (stdSimplex.vertex 0)) (stdSimplex.vertex 0)
        (c (σ.comp (simplexMap i.succAbove))) := by
  rw [coboundary, LinearMap.sum_apply, Finset.sum_apply]
  rfl

/-- **The coboundary.** For every system `θ` of units on the singular edges of a space, the
coboundary of a function on the singular simplices given by `θ`, `EdgeTwist.coboundary`, is its
coboundary as a cochain with coefficients in the system of rank one of the inverse units. -/
theorem coboundary_eq (θ : EdgeTwist X R) (n : ℕ) (φ : SingularSimplex X n → R) :
    θ.coboundary n φ = coboundary (ofUnits (edgeTwistEquiv θ.inv)) n φ := by
  funext σ
  refine Eq.trans ?_ (coboundary_apply (ofUnits (edgeTwistEquiv θ.inv)) φ σ).symm
  refine (θ.coboundary_apply φ σ).trans (Finset.sum_congr rfl fun i _ => ?_)
  have hu : unitAlong (edgeTwistEquiv θ.inv) σ (simplexMap i.succAbove (stdSimplex.vertex 0))
      (stdSimplex.vertex 0) = θ.height σ (simplexVertex (i.succAbove 0)) := by
    rw [show simplexMap i.succAbove (stdSimplex.vertex 0) = simplexVertex (i.succAbove 0) from
      stdSimplex.map_vertex _ _]
    refine (unitAlong_unitsFunctor θ.inv σ _ _).trans (inv_eq_of_mul_eq_one_right ?_)
    exact (θ.segment_trans σ _ _ _).symm.trans (θ.segment_self σ _)
  refine Eq.trans ?_
    (congrArg (fun u : Rˣ => (-1 : ℤ) ^ (i : ℕ) • ((u : R) * φ (σ.face i))) hu).symm
  rw [zsmul_eq_mul, mul_assoc]
  push_cast
  rfl

end Published2.Links.LocalCoefficients
