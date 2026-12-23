import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.ComplRestrict
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.TwoPoints
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The Thom class of the tautological line bundle over the Riemann sphere

The total space of a plane bundle over the sphere is covered by two open pieces, each a copy of
`ℂ × ℂ` with the second coordinate the vector.  If the first piece meets the second one in the
points where the base coordinate of the second is not zero, then restriction to one fibre is a
bijection `H²(E, E₀) → H²(ℂ, ℂ ∖ 0)`: the relative cohomology of `E` with respect to the union
of `E₀` and the first piece is that of `(ℂ², ℂ² ∖ 0)`, which vanishes in the degrees `2` and `3`.

For the tautological bundle the punctured fibre moves to a point inside `E₀`, so a class of
`H²(E, E₀)` that vanishes in `H²(E)` vanishes on the fibre.  So twice the Thom class does not
vanish in the cohomology of the total space, and twice the Euler class is not zero.
-/

open AlgebraicTopology Set Filter Topology

namespace FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology

open _root_.AlgebraicTopology.relativeCohomology

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- A constant map kills the cohomology of positive degree. -/
theorem map_const_eq_zero {Y : Type} [TopologicalSpace Y] {T : Set Y} {n : ℕ} (hn : n ≠ 0)
    (y : Y) (c : relativeCohomology R Y R T n) :
    relativeCohomology.map R R n (ContinuousMap.const X y) (mapsTo_empty _ _ : MapsTo _ (∅ : Set X)
        T) c = 0 := by
  have h : Subsingleton (relativeCohomology R Unit R (∅ : Set Unit) n) :=
    subsingleton_empty_of_subsingleton R R hn
  rw [show relativeCohomology.map R R n (ContinuousMap.const X y) (mapsTo_empty _ _ : MapsTo _ (∅ :
      Set X) T) c =
      relativeCohomology.map R R n (ContinuousMap.const X ()) (mapsTo_empty _ _ : MapsTo _
          (∅ : Set X) (∅ : Set Unit))
        (relativeCohomology.map R R n (ContinuousMap.const Unit y) (mapsTo_empty _ _) c) from
    (relativeCohomology.map_map R R n (ContinuousMap.const Unit y) (ContinuousMap.const X ())
        (mapsTo_empty _ _)
      (mapsTo_empty _ _) c (mapsTo_empty _ _)).symm,
    Subsingleton.elim (relativeCohomology.map R R n (ContinuousMap.const Unit y) (mapsTo_empty _ _)
        c) 0, map_zero]

end FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology
