/-
Every rotation of three-space is that of exactly two unit quaternions.
-/
import Canon.Lemmas.Quaternion.AdPair
import Canon.Published2.Rotation.UnitQuaternion

/-!
# The rotations of the unit quaternions

The homomorphism from the unit quaternions to the rotation group is onto, and two unit quaternions
have the same rotation exactly when they are equal or opposite. A rotation is determined by the
images of the first two basis vectors, and these correspond to the pair `(p i p̄, p j p̄)` of
`Quaternion.adPair`.
-/

open scoped Quaternion

namespace Published2.Rotation

/-- The third column of a rotation matrix is the vector product of the first two. -/
theorem eq_of_columns {M N : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h0 : ∀ r, M.1 r 0 = N.1 r 0) (h1 : ∀ r, M.1 r 1 = N.1 r 1) : M = N := by
  have key : ∀ A : Matrix.specialOrthogonalGroup (Fin 3) ℝ, A.1.transpose = A.1.adjugate :=
    fun A => by
      have h := Matrix.mem_specialOrthogonalGroup_iff.1 A.2
      have h' := (Matrix.mem_orthogonalGroup_iff' _ _).1 h.1
      calc A.1.transpose = A.1.transpose * (A.1 * A.1.adjugate) := by
            rw [Matrix.mul_adjugate, h.2, one_smul, mul_one]
        _ = A.1.adjugate := by rw [← mul_assoc, h', one_mul]
  have h2 : ∀ r, M.1 r 2 = N.1 r 2 := fun r => by
    have hM := congrFun (congrFun (key M) 2) r
    have hN := congrFun (congrFun (key N) 2) r
    rw [Matrix.adjugate_fin_three] at hM hN
    fin_cases r <;> simp_all
  ext r c
  fin_cases c
  · exact h0 r
  · exact h1 r
  · exact h2 r

/-- The column `c` of a rotation matrix, as an imaginary quaternion. -/
noncomputable def column (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : Fin 3) : ℍ[ℝ] :=
  imaginary fun r => M.1 r c

/-- The columns of the rotation of `p` are `p i p̄`, `p j p̄` and `p k p̄`. -/
theorem column_ofUnitQuaternion (p : Metric.sphere (0 : ℍ[ℝ]) 1) (c : Fin 3) :
    column (ofUnitQuaternion p) c = p * imaginary (Pi.single c 1) * star (p : ℍ[ℝ]) := by
  rw [← imaginary_conjMatrix_mulVec, Matrix.mulVec_single_one]
  rfl

/-- The first two columns of the rotation of `p` are the pair `(p i p̄, p j p̄)`. -/
theorem columns_ofUnitQuaternion (p : Metric.sphere (0 : ℍ[ℝ]) 1) :
    (column (ofUnitQuaternion p) 0, column (ofUnitQuaternion p) 1) = Quaternion.adPair p := by
  rw [column_ofUnitQuaternion, column_ofUnitQuaternion, Quaternion.adPair]
  congr 4

theorem eq_of_column {M N : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (h0 : column M 0 = column N 0) (h1 : column M 1 = column N 1) : M = N :=
  eq_of_columns (congrFun (imaginary_injective h0)) (congrFun (imaginary_injective h1))

/-- Two unit quaternions have the same rotation exactly when they are equal or opposite. -/
theorem ofUnitQuaternion_eq_iff {p q : Metric.sphere (0 : ℍ[ℝ]) 1} :
    ofUnitQuaternion p = ofUnitQuaternion q ↔ q = p ∨ q = -p := by
  rw [← Quaternion.adPair_eq_iff, ← columns_ofUnitQuaternion, ← columns_ofUnitQuaternion]
  exact ⟨fun h => by rw [h], fun h => eq_of_column (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- The first two columns of a rotation matrix are anticommuting square roots of `-1`. -/
theorem columns_mem (M : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (column M 0, column M 1) ∈ Quaternion.ImPairs := by
  have h := (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 M.2).1
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
    ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne] at h00 h01 h11
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [column] <;> linarith

/-- Every rotation is that of a unit quaternion. -/
theorem ofUnitQuaternion_surjective : Function.Surjective ofUnitQuaternion := fun M => by
  obtain ⟨p, hp⟩ := Quaternion.exists_adPair_eq (columns_mem M)
  rw [← columns_ofUnitQuaternion] at hp
  exact ⟨p, eq_of_column (congrArg Prod.fst hp) (congrArg Prod.snd hp)⟩

end Published2.Rotation
