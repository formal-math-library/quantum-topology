/-
The covering of the pairs of anticommuting square roots of -1 is that of the rotation group.
-/
import Canon.Lemmas.Links2.Proofs.SpinBall.PairCover
import Canon.Lemmas.Quaternion.KleinTwist

/-!
# Anticommuting square roots of `-1` and rotations

The unit quaternions cover the space `Quaternion.ImPairs` of pairs of anticommuting square roots of
`-1` by `Quaternion.adPairCover`. This space is the rotation group of three-space, the pair being
the first two columns of a rotation matrix, and the covering is the official double covering
`Published2.Rotation.ofUnitQuaternion`.

## Main results

* `Published2.Links.AnticommutingPairs.columns`: the homeomorphism from the rotation group.
* `Published2.Links.AnticommutingPairs.adPairCover_eq`: the two coverings agree.
-/

open Published2.Rotation Quaternion

noncomputable section

namespace Published2.Links.AnticommutingPairs

/-- The first two columns of a rotation matrix, as imaginary quaternions. -/
def columnPair (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ImPairs :=
  ⟨(column M 0, column M 1), columns_mem M⟩

theorem columnPair_comp : columnPair ∘ ofUnitQuaternion = adPairCover :=
  funext fun p => Subtype.ext (columns_ofUnitQuaternion p)

theorem surjective_adPairCover : Function.Surjective adPairCover := fun r =>
  (exists_adPair_eq r.2).imp fun _ h => Subtype.ext h

theorem bijective_columnPair : Function.Bijective columnPair :=
  ⟨fun _ _ h => eq_of_column (congrArg (fun p : ImPairs => p.1.1) h)
    (congrArg (fun p : ImPairs => p.1.2) h), .of_comp (g := ofUnitQuaternion) <| by
      rw [columnPair_comp]
      exact surjective_adPairCover⟩

/-- The rotation group is the space of pairs of anticommuting square roots of `-1`, by taking the
first two columns of a matrix. -/
def columns : Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₜ ImPairs where
  toEquiv := Equiv.ofBijective columnPair bijective_columnPair
  continuous_toFun := by
    refine (SpinBall.continuous_ofUnitQuaternion.isClosedMap.isQuotientMap
      SpinBall.continuous_ofUnitQuaternion ofUnitQuaternion_surjective).continuous_iff.2 ?_
    exact columnPair_comp ▸ isCoveringMap_adPairCover.continuous
  continuous_invFun := by
    refine (isCoveringMap_adPairCover.isLocalHomeomorph.isOpenMap.isQuotientMap
      isCoveringMap_adPairCover.continuous surjective_adPairCover).continuous_iff.2 ?_
    convert SpinBall.continuous_ofUnitQuaternion using 1
    exact funext fun p => (Equiv.ofBijective _ bijective_columnPair).symm_apply_eq.2
      (congrFun columnPair_comp p).symm

/-- The pair of conjugates of `i` and `j` by a unit quaternion is that of its rotation. -/
theorem adPairCover_eq (p : Metric.sphere (0 : ℍ[ℝ]) 1) :
    adPairCover p = columns (ofUnitQuaternion p) :=
  (congrFun columnPair_comp p).symm

end Published2.Links.AnticommutingPairs
