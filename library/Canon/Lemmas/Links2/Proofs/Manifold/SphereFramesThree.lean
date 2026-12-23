/-
The frames of the three-sphere and the rotations of four-space.
-/
import Canon.Lemmas.Links2.Rotation.UnitQuaternion
import Canon.Manifold.Models.SphereFramesThree
import Canon.Published2.Rotation.Four

/-!
# The frames of the three-sphere

The proofs use a homotopy equivalence of the space of frames of the 3-sphere with a product. One
factor is the sphere. The other consists of the pairs of orthogonal imaginary unit quaternions,
which are the first two columns of the rotations of three-space. On orthonormal frames, the columns
of the rotations of four-space, this is the inverse of the official splitting of the rotation group.

## Main results

* `Published2.Links.Manifold.homotopyEquivPair_symm_apply`: the inverse map is the official
  splitting.
* `Published2.Links.Manifold.exists_homotopyEquivPair_eq`: the map, up to orthonormalisation, is the
  inverse of the splitting.
-/

open InnerProductSpace Metric Quaternion Published2.Rotation
open _root_.Manifold.ClosedBall

noncomputable section

namespace Published2.Links.Manifold

/-- A point of the sphere of unit quaternions, in four-space. -/
def toEuclidean (x : sphere (0 : ℍ[ℝ]) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨linearIsometryEquivTuple (x : ℍ[ℝ]), mem_sphere_zero_iff_norm.2
    ((linearIsometryEquivTuple.norm_map _).trans (norm_eq_of_mem_sphere x))⟩

/-- The third column of a rotation is the product of the first two. -/
private theorem column_mul_column (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    column g 0 * column g 1 = column g 2 := by
  obtain ⟨p, rfl⟩ := ofUnitQuaternion_surjective g
  have h : star (p : ℍ[ℝ]) * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere p,
      one_mul, Quaternion.coe_one]
  have hk : imaginary (Pi.single 0 1) * imaginary (Pi.single 1 1) = imaginary (Pi.single 2 1) := by
    ext <;> simp
  simp only [column_ofUnitQuaternion]
  rw [← hk]
  simp only [mul_assoc]
  rw [← mul_assoc (star (p : ℍ[ℝ])) p, h, one_mul]

/-- The columns after the first of the rotation of `(x, g)` are those of `g`, times `x`. -/
private theorem fourHomeomorph_apply_succ (x : sphere (0 : ℍ[ℝ]) 1)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c : Fin 3) (r : Fin 4) :
    (fourHomeomorph (x, g)).1 r c.succ = linearIsometryEquivTuple (column g c * x) r := by
  have e : (fun r => extend g.1 r c.succ) = Fin.cons 0 fun r => g.1 r c := by
    ext r
    refine Fin.cases ?_ (fun r => ?_) r
    · fin_cases c <;> rfl
    · exact congrFun (congrFun (submatrix_extend g.1) r) c
  have h := equivTuple_mulRightMatrix_mulVec x fun r => extend g.1 r c.succ
  rw [Equiv.symm_apply_eq, e] at h
  rw [show column g c = (Quaternion.equivTuple ℝ).symm (Fin.cons 0 fun r => g.1 r c) from rfl]
  refine Eq.trans ?_ ((congrFun h r).trans ?_)
  · rw [← e]
    rfl
  · fin_cases r <;> rfl

/-- **The inverse map.** A point `x` of the 3-sphere and the first two columns of a rotation `g` of
three-space go to the frame whose vectors are the columns of the official rotation of `(x, g)`. -/
theorem homotopyEquivPair_symm_apply (x : sphere (0 : ℍ[ℝ]) 1)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (c r : Fin 4) :
    (SphereFrames.homotopyEquivPair.invFun (⟨_, columns_mem g⟩, toEuclidean x)).1 c r =
      (fourHomeomorph (x, g)).1 r c := by
  have hx : PositiveFrames.toQuat (toEuclidean x).1 = x :=
    PositiveFrames.toQuat_linearIsometryEquivTuple _
  change PositiveFrames.pairFrame (column g 0, column g 1) (toEuclidean x).1 c r = _
  refine Fin.cases ?_ (fun c => ?_) c
  · refine (congrArg (linearIsometryEquivTuple · r) (firstColumn_mul_extend x g)).symm.trans ?_
    fin_cases r <;> rfl
  · rw [fourHomeomorph_apply_succ]
    fin_cases c
    · change linearIsometryEquivTuple (column g 0 * _) r = _
      rw [hx]
      rfl
    · change linearIsometryEquivTuple (column g 1 * _) r = _
      rw [hx]
      rfl
    · change linearIsometryEquivTuple (column g 0 * column g 1 * _) r = _
      rw [hx, column_mul_column]
      rfl

/-- **The equivalence.** Every frame of the 3-sphere goes to a point `x` of the sphere and the first
two columns of a rotation `g` of three-space, and the official rotation of `(x, g)` has for columns
the vectors of the Gram–Schmidt orthonormalisation of the frame. -/
theorem exists_homotopyEquivPair_eq (w : SphereFrames 3) :
    ∃ (x : sphere (0 : ℍ[ℝ]) 1) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      SphereFrames.homotopyEquivPair w = (⟨_, columns_mem g⟩, toEuclidean x) ∧
      ∀ c r, (fourHomeomorph (x, g)).1 r c = gramSchmidtNormed ℝ w.1 c r := by
  obtain ⟨p, hp⟩ := Quaternion.exists_adPair_eq (SphereFrames.homotopyEquivPair w).1.2
  let x : sphere (0 : ℍ[ℝ]) 1 :=
    ⟨linearIsometryEquivTuple.symm (SphereFrames.homotopyEquivPair w).2.1,
      mem_sphere_zero_iff_norm.2 ((linearIsometryEquivTuple.symm.norm_map _).trans
        (norm_eq_of_mem_sphere _))⟩
  have h : SphereFrames.homotopyEquivPair w =
      (⟨_, columns_mem (ofUnitQuaternion p)⟩, toEuclidean x) := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact hp.symm.trans (columns_ofUnitQuaternion p).symm
    · exact (linearIsometryEquivTuple.apply_symm_apply _).symm
  refine ⟨x, ofUnitQuaternion p, h, fun c r => ?_⟩
  rw [← homotopyEquivPair_symm_apply, ← h, ← SphereFrames.coe_ofPair_toPair]
  rfl

end Published2.Links.Manifold
