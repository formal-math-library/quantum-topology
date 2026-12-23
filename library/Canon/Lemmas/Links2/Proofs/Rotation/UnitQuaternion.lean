/-
Rotations and conjugation by unit quaternions.
-/
import Canon.Lemmas.Links2.Rotation.UnitQuaternion
import Canon.Lemmas.Quaternion.FreeAction
import Canon.Lemmas.Quaternion.KleinTwist
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Published2.Rotation.Poles

/-!
# Rotations and conjugation by unit quaternions

The proofs do without the rotation group of three-space.  In place of a rotation they use its first
two columns, a pair of anticommuting square roots of `-1`, and in place of a group of rotations the
group of the unit quaternions above it.

## Main results

* `Published2.Links.Rotation.pairHomeomorph`: the homeomorphism from the rotation group to the space
  of pairs, which takes the double covering `Published2.Rotation.ofUnitQuaternion` to
  `Quaternion.adPairCover` by `Published2.Links.Rotation.pairHomeomorph_ofUnitQuaternion`.
* `Published2.Links.Rotation.image_poles`: the poles of a group of unit quaternions are those of its
  group of rotations.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace Published2.Links.Rotation

open Published2.Rotation

/-- The first two columns of a rotation matrix, as a pair of anticommuting square roots of `-1`. -/
private def pair (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Quaternion.ImPairs :=
  ⟨(column M 0, column M 1), columns_mem M⟩

private theorem pair_ofUnitQuaternion (p : sphere (0 : ℍ[ℝ]) 1) :
    pair (ofUnitQuaternion p) = Quaternion.adPairCover p :=
  Subtype.ext (columns_ofUnitQuaternion p)

private theorem bijective_pair : Function.Bijective pair :=
  ⟨fun M N h => eq_of_column (congrArg (·.1.1) h) (congrArg (·.1.2) h), fun r => by
    obtain ⟨p, hp⟩ := Quaternion.exists_adPair_eq r.2
    exact ⟨ofUnitQuaternion p, (pair_ofUnitQuaternion p).trans (Subtype.ext hp)⟩⟩

private theorem continuous_pair : Continuous pair := by
  have h (c : Fin 3) :
      Continuous fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ => column M c := by
    have he (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : column M c =
        M.1 0 c • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + M.1 1 c • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
          M.1 2 c • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
      ext <;> simp [column]
    have hc (r : Fin 3) : Continuous fun M : Matrix.specialOrthogonalGroup (Fin 3) ℝ => M.1 r c :=
      continuous_subtype_val.matrix_elem r c
    simp only [he]
    exact (((hc 0).smul continuous_const).add ((hc 1).smul continuous_const)).add
      ((hc 2).smul continuous_const)
  exact ((h 0).prodMk (h 1)).subtype_mk _

/-- The rotation group is homeomorphic to the space of the pairs of anticommuting square roots of
`-1`: a rotation has its first two columns as its pair. -/
def pairHomeomorph : Matrix.specialOrthogonalGroup (Fin 3) ℝ ≃ₜ Quaternion.ImPairs :=
  have := Matrix.compactSpace_specialOrthogonalGroup 3
  continuous_pair.homeoOfEquivCompactToT2 (f := .ofBijective pair bijective_pair)

/-- **The two double coverings by the unit quaternions agree.**  The pair of the rotation of a unit
quaternion is the pair `Quaternion.adPairCover`. -/
theorem pairHomeomorph_ofUnitQuaternion (p : sphere (0 : ℍ[ℝ]) 1) :
    pairHomeomorph (ofUnitQuaternion p) = Quaternion.adPairCover p :=
  pair_ofUnitQuaternion p

/-- **The poles agree.**  For every group of unit quaternions the poles, unit imaginary quaternions,
are the poles of the group of the rotations of its elements. -/
theorem image_poles (A : Subgroup (sphere (0 : ℍ[ℝ]) 1)) :
    (fun x : EuclideanSpace ℝ (Fin 3) => imaginary x) '' poles (A.map ofUnitQuaternion) =
      Quaternion.poles A := by
  have hs (a : sphere (0 : ℍ[ℝ]) 1) : ofUnitQuaternion a = 1 ↔ Quaternion.IsSign a := by
    rw [← map_one ofUnitQuaternion, eq_comm, ofUnitQuaternion_eq_iff, Quaternion.IsSign]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  have hf (a : sphere (0 : ℍ[ℝ]) 1) (x : EuclideanSpace ℝ (Fin 3)) :
      (ofUnitQuaternion a).1.toEuclideanLin x = x ↔ (a : ℍ[ℝ]) * imaginary x = imaginary x * a := by
    rw [← Quaternion.conj_eq_iff_commute, ← imaginary_conjMatrix_mulVec,
      imaginary_injective.eq_iff]
    exact (WithLp.ofLp_injective 2).eq_iff.symm
  have hn (x : EuclideanSpace ℝ (Fin 3)) : ‖imaginary x‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (imaginary x)), sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [Fin.sum_univ_three]
  ext u
  constructor
  · rintro ⟨x, ⟨hx, _, ⟨a, ha, rfl⟩, h1, hax⟩, rfl⟩
    exact ⟨Quaternion.mul_self_eq_neg_one rfl ((hn x).trans hx), a, ha, mt (hs a).2 h1,
      (hf a x).1 hax⟩
  · rintro ⟨hu, a, ha, h1, hau⟩
    have hi := imaginary_coordinates (Quaternion.re_eq_zero_of_mul_self hu)
    set x : EuclideanSpace ℝ (Fin 3) := .toLp 2 (coordinates u)
    have hu1 : ‖u‖ * ‖u‖ = 1 := by rw [← norm_mul, hu, norm_neg, norm_one]
    refine ⟨x, ⟨?_, _, ⟨a, ha, rfl⟩, mt (hs a).1 h1, (hf a x).2 ?_⟩, hi⟩
    · rw [← hn]
      exact (congrArg norm hi).trans
        ((pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 ((sq _).trans hu1))
    · exact hi.symm ▸ hau

end Published2.Links.Rotation
