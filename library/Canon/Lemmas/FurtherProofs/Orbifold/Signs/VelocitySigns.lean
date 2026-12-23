/-
The signs of trajectories of index one over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OneEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.ConstantSign

/-!
# Signs of trajectories

The velocity of a trajectory of index one solves the linearised equation.  With a further equation
which is positive on the velocity, the linearised equation has a sign.  It does not depend on the
further equation.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsVelocityOperator.signs_eq`
-/

open MeasureTheory Module
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm IsOperatorClass Orients corner)
open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

/-- Equations which are positive on the solutions give the same sign. -/
private theorem sign_eq_of_pos {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {𝒟 : Set (X →L[ℝ] Y)} {σ : BorderFunction X Y} (hσ : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟)
    {S R : X × (Fin 0 → ℝ) →L[ℝ] Y × (Fin 1 → ℝ)} (hS : corner S ∈ 𝒟) (hSi : S.IsInvertible)
    (hR : R.IsInvertible) (hc : corner R = corner S) {v : X} (hv : (S (v, 0)).1 = 0)
    (h0 : 0 < (S (v, 0)).2 0) (h1 : 0 < (R (v, 0)).2 0) : σ R = σ S := by
  have h2 := (hσ.orientation h𝒟).sign_eq_sign_apply_mul (z := ⟨corner S, hS⟩) rfl rfl rfl hSi hc hR
    hv h0 0
  rw [sign_pos h1] at h2
  exact h2.trans (one_mul _)

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} (hE : finrank ℝ E = 3) {A B : {B // N.term.IsCritical B}}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.term.IsTrajectory A.1 B.1 a) {K S}
  (hS : N.IsVelocityOperator a K S) (D : N.NormalSigns)
include hE ha hS

theorem IsVelocityOperator.corner_mem_lines : corner S ∈ N.lines (-1)
    (Label.term (v := D.unitForm) (.inl B)) (Label.term (v := D.unitForm) (.inl A)) :=
  hS.corner_eq ▸ operator_mem_lines hE ha

/-- **The sign of a trajectory** does not depend on the equation which is positive on the
velocity. -/
theorem IsVelocityOperator.signs_eq (hN : N.term.IsRegular)
    {R : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)} (hR : R.IsInvertible)
    (hc : corner R = corner S) (h0 : 0 < (R (K, 0)).2 0) :
    D.signs (.inl B) (.inl A) R = D.signs (.inl B) (.inl A) S := by
  have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
  exact sign_eq_of_pos ((D.areNormalSigns.isNormalLine h1).orients (.inl B) (.inl A))
    (isGlueing_lines h1 (Label.isInvertible_line hN) 0 (.inl A) _ _).second
      (hS.corner_mem_lines hE ha D) hS.isInvertible hR hc hS.apply_eq_zero hS.pos h0

end SliceDatum

end FurtherProofs.Orbifold
