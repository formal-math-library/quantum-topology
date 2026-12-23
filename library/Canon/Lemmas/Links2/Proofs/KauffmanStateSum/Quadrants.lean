import Canon.Lemmas.Links2.Proofs.KauffmanStateSum.CornerWeight

/-!
# The weights of the quadrants of a crossing

The proofs about the Kauffman state sum give the four quadrants of a crossing the weights `wN`,
`wS`, `wW` and `wE`, units of a commutative ring that depend on a unit `u`, on the directions of the
two strands above the crossing and on the upper strand.  These are the values at `u` of the factors
`(-1) ^ M * t ^ A` that the official contributions of the four corners give, for all directions and
both kinds of crossings.  All four are values of `BorderedKnot.StateSum.quadrant`.

## Main results

* `Published2.Links.KauffmanStateSum.wN_eq`, `wS_eq`, `wW_eq`, `wE_eq`
* `Published2.Links.KauffmanStateSum.quadrant_eq`
-/

namespace Published2.Links.KauffmanStateSum

open BorderedKnot BorderedKnot.StateSum

variable {R : Type*} [CommRing R] (u : Rˣ) (S : Finset ℕ) (i : ℕ) (cp : Bool)

/-- The weight of the northern quadrant is the factor of the northern corner. -/
theorem wN_eq : (wN u (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp : R) =
    cornerFactor u S i cp .north :=
  cornerWeight_eq u S i cp .north

/-- The weight of the southern quadrant is the factor of the southern corner. -/
theorem wS_eq : (wS u (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp : R) =
    cornerFactor u S i cp .south :=
  cornerWeight_eq u S i cp .south

/-- The weight of the western quadrant is the factor of the western corner. -/
theorem wW_eq : (wW u (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp : R) =
    cornerFactor u S i cp .west :=
  cornerWeight_eq u S i cp .west

/-- The weight of the eastern quadrant is the factor of the eastern corner. -/
theorem wE_eq : (wE u (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp : R) =
    cornerFactor u S i cp .east :=
  cornerWeight_eq u S i cp .east

/-- The common form `quadrant` of the four weights is the factor of a corner `q`.  It asks
whether `q` lies between the two ends that point away from the crossing, or between the two others,
which point away once both strands are reversed. -/
theorem quadrant_eq (q : Corner) :
    (quadrant (signUnit u (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp)
      (decide (q = Corner.betweenOutgoing S i))
      (decide (q = Corner.betweenOutgoing ({i, i + 1} \ S) i)) : R) =
    cornerFactor u S i cp q := by
  rw [← cornerWeight_eq]
  congr 1
  by_cases h : i ∈ S <;> by_cases h' : i + 1 ∈ S <;> cases q <;>
    simp [h, h', Corner.betweenOutgoing, cornerWeight, wN, wS, wW, wE]

end Published2.Links.KauffmanStateSum
