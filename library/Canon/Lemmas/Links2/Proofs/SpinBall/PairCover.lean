import Canon.Lemmas.Links2.Rotation.UnitQuaternion
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.PairCover

/-!
# The double cover of orthonormal pairs and the rotations of unit quaternions

The proofs send a unit quaternion `q` to the orthonormal pair `(q i q̄, q j q̄)` of imaginary
quaternions.  The space of such pairs is the rotation group, since a rotation matrix is determined
by its first two columns, and the map of the proofs is the official double covering.

## Main results

* `Published2.Links.SpinBall.rotationHomeomorph`: the homeomorphism from the rotation group to the
  space of orthonormal pairs.
* `Published2.Links.SpinBall.pairMap_eq`: the two double coverings agree.
-/

open Canon.SpinBall Published2.Rotation
open scoped Quaternion

noncomputable section

namespace Published2.Links.SpinBall

/-- The first two columns of the rotation of a unit quaternion `q` are `q i q̄` and `q j q̄`. -/
theorem columns_eq_pairMap (q : UnitQuaternion) :
    (column (ofUnitQuaternion q) 0, column (ofUnitQuaternion q) 1) = (pairMap q).1 :=
  columns_ofUnitQuaternion q

/-- The first two columns of a rotation matrix, as an orthonormal pair of imaginary quaternions. -/
def columnPair (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Pair :=
  ⟨(column M 0, column M 1), by
    obtain ⟨q, rfl⟩ := ofUnitQuaternion_surjective M
    rw [columns_eq_pairMap]
    exact (pairMap q).2⟩

/-- The columns of the rotation of a unit quaternion are its pair. -/
theorem columnPair_comp : columnPair ∘ ofUnitQuaternion = pairMap :=
  funext fun q => Subtype.ext (columns_eq_pairMap q)

/-- The columns give a bijection between the rotations and the pairs. -/
theorem bijective_columnPair : Function.Bijective columnPair :=
  ⟨fun _ _ h => eq_of_column (congrArg (fun p : Pair => p.1.1) h)
    (congrArg (fun p : Pair => p.1.2) h), .of_comp (g := ofUnitQuaternion) <| by
      rw [columnPair_comp]
      exact surjective_pairMap⟩

/-- The rotation of a unit quaternion depends continuously on it. -/
theorem continuous_ofUnitQuaternion : Continuous ofUnitQuaternion := by
  refine Continuous.subtype_mk (continuous_matrix fun r c => ?_) _
  have h : Continuous fun p : UnitQuaternion =>
      (p : ℍ[ℝ]) * imaginary (Pi.single c 1) * star (p : ℍ[ℝ]) := by fun_prop
  fin_cases r
  · exact Quaternion.continuous_imI.comp h
  · exact Quaternion.continuous_imJ.comp h
  · exact Quaternion.continuous_imK.comp h

/-- The rotation group is the space of orthonormal pairs of imaginary quaternions, by taking the
first two columns of a matrix. -/
def rotationHomeomorph : Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₜ Pair where
  toEquiv := Equiv.ofBijective columnPair bijective_columnPair
  continuous_toFun := by
    refine (continuous_ofUnitQuaternion.isClosedMap.isQuotientMap continuous_ofUnitQuaternion
      ofUnitQuaternion_surjective).continuous_iff.2 ?_
    exact columnPair_comp ▸ continuous_pairMap
  continuous_invFun := by
    refine isQuotientCoveringMap_pairMap.toIsQuotientMap.continuous_iff.2 ?_
    convert continuous_ofUnitQuaternion using 1
    exact funext fun q => (Equiv.ofBijective _ bijective_columnPair).symm_apply_eq.2
      (congrFun columnPair_comp q).symm

/-- **The double cover.**  The pair of a unit quaternion is that of its rotation. -/
theorem pairMap_eq (q : UnitQuaternion) : pairMap q = rotationHomeomorph (ofUnitQuaternion q) :=
  (congrFun columnPair_comp q).symm

end Published2.Links.SpinBall
