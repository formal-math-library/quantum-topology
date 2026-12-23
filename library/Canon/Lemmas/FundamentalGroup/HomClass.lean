/-
Homomorphisms from a fundamental group preserve products.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Homomorphisms from a fundamental group

The fundamental group is the monoid of endomorphisms of a point in the fundamental groupoid.  So a
search for `MulHomClass (FundamentalGroup X x →* G)` first tries the ring structures on
endomorphisms.  The instance below is found at once.
-/

/-- Homomorphisms from a fundamental group preserve products. -/
instance FundamentalGroup.mulHomClass {X : Type*} [TopologicalSpace X] {x : X} {G : Type*}
    [MulOneClass G] : MulHomClass (FundamentalGroup X x →* G) (FundamentalGroup X x) G :=
  MonoidHomClass.toMulHomClass
