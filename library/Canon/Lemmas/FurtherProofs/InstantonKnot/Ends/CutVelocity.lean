/-
The velocity of a gradient line, cut off, in the linearised equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Pointwise

/-!
# Cutting off the velocity

The velocity of a gradient line of the perturbed Chern-Simons function solves the linearised
equation of anti-self-duality over the cylinder.  If it is multiplied by a function of the time,
only the derivative of this function is left.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.deformation_smul_velocity`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- **The linearised equation on the velocity** of a gradient line, cut off. -/
theorem deformation_smul_velocity {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : Set ℝ}
    (h : N.term.IsFlowLine s a) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {p : ℝ × N.Slice}
    (hp : s ∈ 𝓝 p.1) :
    N.bundle.cylinder.deformation (pathForm a) (fun q => χ q.1 • pathForm (pathVelocity a) q) p +
      N.perturbation.deriv (pathForm a) (fun q => χ q.1 • pathForm (pathVelocity a) q) p =
        deriv χ p.1 • pathForm (pathVelocity a) p := by
  have hv := h.isConnectionPath.velocity
  have h1 := QuaternionBundle.deformation_smul (pathForm a) (χ := fun q : ℝ × N.Slice => χ q.1)
    (hχ.contMDiff.comp contMDiff_fst) (hv.isConnection_pathForm.1.isDiffAt p)
  have h2 : N.bundle.cylinder.deformation (pathForm a) (pathForm (pathVelocity a)) p =
      -headForm 3 ℍ[ℝ] (N.term.deriv (a p.1) (pathVelocity a p.1) p.2) :=
    (h.deformation_velocity hp p.2).trans (PiLp.ext (Fin.cases neg_zero.symm fun i => rfl))
  have h3 : N.perturbation.deriv (pathForm a) (fun q => χ q.1 • pathForm (pathVelocity a) q) p =
      χ p.1 • headForm 3 ℍ[ℝ] (N.term.deriv (a p.1) (pathVelocity a p.1) p.2) := by
    refine (one_smul ℝ _).trans ?_
    rw [← map_smul]
    exact congrArg (headForm 3 ℍ[ℝ]) (congrFun (N.term.deriv_smul (χ p.1)
      (h.isConnectionPath.isConnection p.1) (hv.isConnection p.1)) p.2)
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × N.Slice => χ q.1) p :=
    (hχ.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)
  have h4 : ∑ k, frameDeriv N.frame.cylinder.frame k (fun q : ℝ × N.Slice => χ q.1) p •
      valueSymbol ℍ[ℝ] k (pathForm (pathVelocity a) p) =
        deriv χ p.1 • pathForm (pathVelocity a) p := by
    rw [Fin.sum_univ_succ, valueSymbol_zero, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · exact congrArg (· • pathForm (pathVelocity a) p) (frameDeriv_cylinderFrame_zero hd)
    · have h5 : frameDeriv N.frame.cylinder.frame i.succ (fun q : ℝ × N.Slice => χ q.1) p = 0 :=
        (frameDeriv_cylinderFrame_succ hd i).trans (frameDeriv_fun_const _ i (χ p.1) _)
      rw [h5, zero_smul]
  rw [h1, h2, h3, h4, smul_neg]
  abel

end FurtherProofs.InstantonKnot.SliceDatum
