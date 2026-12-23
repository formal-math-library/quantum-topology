/-
Parts of a framed four-manifold which are products of an interval with a closed three-manifold.
-/
import Canon.AlgebraicTopology.InstantonFloer.Moduli.Cylinder
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.FrameChange

/-!
# The frame of a cylinder turned by rotations

* `FurtherProofs.PropertyP.turnedFrame`: the frame of a cylinder turned by rotations.
* `FurtherProofs.PropertyP.sum_column_mul_column`: the columns of a rotation are orthonormal.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The frame of a cylinder turned by rotations. -/
def turnedFrame (f : Fin 3 → (y : N) → TangentSpace J y) (R : N → Matrix (Fin 4) (Fin 4) ℝ) :
    Fin 4 → (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p :=
  fun k p => ∑ i, (R p.2)ᵀ k i • cylinderFrame f i p

variable {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- The columns of a rotation are orthonormal. -/
theorem sum_column_mul_column {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i l : Fin 4) :
    ∑ k, A k i * A k l = if i = l then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1) i) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

end FurtherProofs.PropertyP
