import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The cohomology ring of a space and of a pair

For a topological space `X` and a commutative ring `R`, the cup product makes the direct sum of
the singular cohomology groups `H^n(X; R)` a ring with identity, and an `R`-algebra.  For a
subset `S` of `X` the cup product of two cochains that vanish on the singular simplices of `S`
vanishes on them too, so the direct sum of the relative cohomology groups `H^n(X, S; R)` is an
associative ring as well, in general without identity.

## Main definitions

* `AlgebraicTopology.singularCohomologyRing R X`: the cohomology ring `H^*(X; R)`, as an
  `R`-algebra.
* `AlgebraicTopology.relativeSingularCohomologyRing R X S`: the relative cohomology ring
  `H^*(X, S; R)`, an associative `R`-bilinear multiplication on the direct sum of the groups
  `H^n(X, S; R)`, which makes it a ring without identity
  (`FurtherProofs.DInvariant.AlgebraicTopology.relativeSingularCohomologyRing.instNonUnitalRing`).
-/

universe u w

open DirectSum

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]

/-! ### The cohomology ring of a space -/

/-- The graded multiplication of singular cohomology with coefficients in the ring `R`: the cup
product for the multiplication of `R`. -/
noncomputable instance singularCohomologyB.gMul :
    GradedMonoid.GMul (fun n : ℕ => singularCohomologyB R X R n) :=
  ⟨fun α β => cupProductB (LinearMap.mul R R) α β⟩

/-- The graded unit of singular cohomology with coefficients in the ring `R`: the class in
degree `0` of the cocycle that takes every point to `1`. -/
noncomputable instance singularCohomologyB.gOne :
    GradedMonoid.GOne (fun n : ℕ => singularCohomologyB R X R n) :=
  ⟨Submodule.Quotient.mk (constantCocycle R X (1 : R))⟩

/-- Singular cohomology with coefficients in the ring `R` is a graded ring: the cup product is
bilinear and associative, and the class of the constant cocycle `1` is a unit on both sides. -/
noncomputable instance singularCohomologyB.gRing :
    DirectSum.GRing (fun n : ℕ => singularCohomologyB R X R n) where
  mul_zero _ := map_zero _
  zero_mul b := LinearMap.map_zero₂ _ b
  mul_add _ b c := map_add _ b c
  add_mul a b c := LinearMap.map_add₂ _ a b c
  one_mul := fun ⟨_, y⟩ => gradedMonoid_mk_cupProductB_constantCocycle_left _ _ (by simp) y
  mul_one := fun ⟨p, x⟩ =>
    congrArg (GradedMonoid.mk p) (cupProductB_constantCocycle_right _ _ (by simp) x)
  mul_assoc := fun ⟨_, x⟩ ⟨_, y⟩ ⟨_, z⟩ =>
    gradedMonoid_mk_cupProductB_assoc _ _ _ _ (by simp [mul_assoc]) x y z
  natCast n := n • GradedMonoid.GOne.one
  natCast_zero := zero_smul ℕ _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • GradedMonoid.GOne.one
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

end FurtherProofs.DInvariant.AlgebraicTopology
