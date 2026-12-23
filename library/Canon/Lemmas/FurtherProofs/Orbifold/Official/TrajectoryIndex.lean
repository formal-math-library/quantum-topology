/-
The index of trajectories over a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Classes
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OntoAlong
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Operator

/-!
# The index of trajectories over a bifold

The index of a trajectory on a marked bundle over a closed bifold is that of the linearised equation
of anti-self-duality over the cylinder.

## Main result

* `FurtherProofs.Orbifold.Official.hasIndex_of_isTrajectory`
-/

open scoped Manifold Quaternion
open Module InstantonWeb
open FurtherProofs.InstantonKnot (pathForm)

namespace FurtherProofs.Orbifold.Official

variable {N : BifoldSlice} {S : SliceTerm N.quaternions} {U w : Set N.Space}
  {π : InstantonWeb.Perturbation N.atlas U w} {L : SpinLift N.bundle (U \ (N.singular ∪ w))}
  {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {u : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The index of a trajectory.** -/
theorem hasIndex_of_isTrajectory
    (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
    (hR : S.IsRegular) (h : S.IsTrajectory X Y u) :
    HasIndex N.metric π L (fun r => N.form + ofForm N.metric N.convex_domain N.bundle (u r))
      ((N.datum S).operator (pathForm u)).toLinearMap.index := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have : Nonempty N.Slice := N.nonempty
  have : SecondCountableTopology N.Slice :=
    inferInstanceAs (SecondCountableTopology (N.datum S).Slice)
  have h1 : (N.datum S).bundle.cylinder.theory.IsField (pathForm u) :=
    SliceDatum.isField_pathForm (N := N.datum S) hE h
  obtain ⟨C₀, hC₀⟩ := (N.datum S).frame.exists_isSobolevPiece_cylinder
  have hC := (N.datum S).bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have h2 : (S.line.sliceDeriv h1.1 h1.2 hC 0).IsFredholm :=
    h.isFredholm_sliceDeriv hE hR h1.1 h1.2 hC
  have h3 : ((N.datum S).operator (pathForm u)).toLinearMap.index =
      (S.line.sliceDeriv h1.1 h1.2 hC 0).toLinearMap.index := by
    rw [SliceDatum.operator_eq h1 hC]
    rfl
  rw [h3]
  exact hasIndex_of_realises (realises_of_isTrajectory N.metric N.isOriented N.convex_domain
    N.isConnection hS h hR h1.1 h1.2 hC) h2

end FurtherProofs.Orbifold.Official
