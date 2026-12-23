/-
Functoriality of the cohomology ring.
-/
import Canon.AlgebraicTopology.CohomologyRing

/-!
# Pullback of cohomology rings

A continuous map `f : X → Y` induces a homomorphism of algebras `H^*(Y; R) → H^*(X; R)`, the
degreewise pullback of classes, because cup products are natural and the unit class pulls back to
the unit class.  The pullback is typed on the direct sums that carry
`AlgebraicTopology.singularCohomologyRing`.

## Main definitions and results

* `AlgebraicTopology.commute_of_even`: a homogeneous element of even degree is central.
-/

universe u w

open DirectSum

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A homogeneous element of even degree commutes with every homogeneous element. -/
theorem of_mul_of_comm_of_even {n : ℕ} (hn : Even n) (a : singularCohomologyB R X R n) {m : ℕ}
    (c : singularCohomologyB R X R m) :
    DirectSum.of (fun k => singularCohomologyB R X R k) n a *
        DirectSum.of (fun k => singularCohomologyB R X R k) m c =
      DirectSum.of (fun k => singularCohomologyB R X R k) m c *
        DirectSum.of (fun k => singularCohomologyB R X R k) n a := by
  have hf : (LinearMap.mul R R).flip = LinearMap.mul R R := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp
  have key := gradedMonoid_mk_cupProductB_comm (LinearMap.mul R R) a c
  rw [(hn.mul_right m).neg_one_pow, one_smul, hf] at key
  exact (DirectSum.of_mul_of _ _).trans
    ((DirectSum.of_eq_of_gradedMonoid_eq key).trans (DirectSum.of_mul_of _ _).symm)

/-- A homogeneous element of even degree is central in the cohomology ring. -/
theorem commute_of_even {n : ℕ} (hn : Even n) (a : singularCohomologyB R X R n)
    (b : ⨁ k, singularCohomologyB R X R k) :
    Commute (DirectSum.of (fun k => singularCohomologyB R X R k) n a) b := by
  induction b using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of m c => exact of_mul_of_comm_of_even R hn a c
  | add x y hx hy => exact hx.add_right hy

end FurtherProofs.RationalSurgery.AlgebraicTopology
