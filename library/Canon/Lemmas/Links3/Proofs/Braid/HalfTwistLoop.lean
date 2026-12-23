import Canon.Braid.Artin.Proofs

/-!
# Half twists of two neighbouring points

`ConfigurationSpace.rotation` and `Braid.halfTwistLoop` are the counterclockwise half turn of two
neighbouring points of a row of `n` points of the plane, the other points staying. The rows are the
standard punctures of the unit disc and the points `1, …, n`. The affine map
`ConfigurationSpace.toPunctures` carries the second row to the first and the second half turn to the
first, and it gives an isomorphism of the two fundamental groups.

## Main results

* `planeBaseEquiv`: the isomorphism of the fundamental groups.
* `planeBaseEquiv_halfTwistLoop`: it sends one half twist to the other.
-/

open ConfigurationSpace UnorderedConfigurationSpace

namespace Published3.Links.HalfTwistLoop

/-- The affine map carries the points `1, …, n` to the standard punctures. -/
theorem congrHomeomorph_planeBase (n : ℕ) :
    congrHomeomorph (toPunctures n) (Braid.planeBase n) = basePoint n :=
  congrHomeomorph_natTuple

/-- The isomorphism of fundamental groups given by the affine map that carries `1, …, n` to the
standard punctures. -/
noncomputable def planeBaseEquiv (n : ℕ) :
    FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n) ≃*
      FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n) :=
  MulEquiv.ofBijective _
    ((congrHomeomorph (toPunctures n)).bijective_mapOfEq (congrHomeomorph_planeBase n))

/-- The isomorphism sends the half twist of the points `j + 1` and `j + 2` to the rotation of the
corresponding standard punctures. -/
theorem planeBaseEquiv_halfTwistLoop {n : ℕ} (j : Fin (n - 1)) :
    planeBaseEquiv n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (Braid.halfTwistLoop j))) = rotation n j := by
  rw [planeBaseEquiv, MulEquiv.ofBijective_apply, FundamentalGroup.mapOfEq_apply]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => ?_))))
  exact (congrArg _ (Braid.halfTwistPoints_eq_halfTurnPoint j t k)).trans
    (toPunctures_halfTurnPoint j k t)

end Published3.Links.HalfTwistLoop
