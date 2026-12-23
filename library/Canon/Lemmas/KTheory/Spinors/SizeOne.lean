/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.PlaneSpinors

/-!
# Spinors of the groups of matrices of size one

A group of unitary matrices of size one fixes the plane of all matrices of size one, so this plane
has spinors.  If the group has no Lie algebra, then it has an orientation in degree zero.

## Main definitions

* `KTheory.Spinors.entryEquiv`: the matrices of size one as the complex plane.
* `KTheory.Spinors.discreteOrientation`: the orientation.
-/

noncomputable section

namespace KTheory.Spinors

open ConjugationTwisting

variable {G : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ)}

/-- The matrices of size one, as the complex plane. -/
def entryEquiv : MatrixConj G ≃L[ℝ] ℂ where
  toFun A := A.out 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := MatrixConj.mk (Matrix.of fun _ _ => z)
  left_inv A := by
    refine Matrix.ext fun i j => ?_
    change A.out 0 0 = A.out i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  right_inv _ := rfl
  continuous_toFun := (continuous_id (X := Matrix (Fin 1) (Fin 1) ℂ)).matrix_elem 0 0
  continuous_invFun := continuous_matrix fun _ _ => continuous_id

/-- A group of matrices of size one fixes every matrix of size one. -/
theorem smul_matrixConj (g : G) (A : MatrixConj G) : g • A = A := by
  refine Matrix.ext fun i j => ?_
  have hu : toMatrix G g * star (toMatrix G g) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (g : Matrix.unitaryGroup (Fin 1) ℂ).2
  change (toMatrix G g * A.out * star (toMatrix G g)) i j = A.out i j
  have hc : toMatrix G g * A.out = A.out * toMatrix G g := by
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]
  rw [hc, mul_assoc, hu, mul_one]

/-- The spinors of the matrices of size one. -/
def entrySpinors : SpinorModule G (MatrixConj G) MatrixConj.form :=
  planeSpinors entryEquiv smul_matrixConj fun A => by
    simp [MatrixConj.form, show entryEquiv A = A.out 0 0 from rfl]

/-- The orientation in degree zero of a group of matrices of size one without Lie algebra. -/
def discreteOrientation [Subsingleton (AdjointSpace G)] : SpinOrientation G 0 :=
  have : Subsingleton (ThomSpace G 0) := ⟨fun _ _ => Prod.ext (Subsingleton.elim _ _)
    (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)⟩
  { lie := zeroSpinors fun v => by
      rw [Subsingleton.elim v 0]
      change (∑ _i : Fin 1, ∑ _j : Fin 1, Complex.normSq 0) +
        ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ^ 2 = 0
      simp
    matrices := entrySpinors }

end KTheory.Spinors

end
