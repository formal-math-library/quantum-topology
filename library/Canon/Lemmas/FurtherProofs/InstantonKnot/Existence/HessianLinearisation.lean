/-
The extended Hessian of a perturbed connection as the linearised gradient vector field.
-/
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.GradientPath

/-!
# The extended Hessian is the linearised gradient

The block on 1-forms of the extended Hessian at a connection `B` is the derivative of the perturbed
gradient vector field `*F + V` on the line `B + s b`, for every perturbation.

## Main results

* `InstantonWeb.hasDerivAt_vectorField_add_smul`: the derivative of the vector field on a line.
-/

open scoped Manifold ContDiff
open GaugeAnalysis FurtherProofs.InstantonKnot

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}

/-- **The extended Hessian is the linearised gradient.**  On a 1-form `b` of the adjoint bundle its
second component is the derivative of the perturbed gradient vector field `*F + V` on the line
`B + s b`. -/
theorem hasDerivAt_vectorField_add_smul [IsManifold I ∞ M] [T2Space M] (g : BifoldMetric A)
    (π : Perturbation A U w) (L : SpinLift P (U \ (S ∪ w))) {B b : FrameOneForm A}
    (hB : P.IsConnection B) (hb : P.IsOneForm b) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (μ : Fin 3) :
    HasDerivAt (fun s : ℝ => vectorField g π L (B + s • b) i x μ)
      ((extendedHessian g π L B (0, b)).2 i x μ) 0 := by
  have hn := (A.isOpen_domain i).mem_nhds hx
  have hl : ∀ j y ν, HasDerivAt (fun s : ℝ => (B + s • b) j y ν) (b j y ν) 0 := fun j y ν => by
    simpa using! ((hasDerivAt_id (0 : ℝ)).smul_const (b j y ν)).const_add (B j y ν)
  have hv : (velocity (fun s : ℝ => B + s • b) 0).2 = b := by
    funext j y ν
    exact (hl j y ν).deriv
  have h1 := hasDerivAt_vectorField_line g L
    (fun ν => ((hB.1 i ν).contDiffAt hn).differentiableAt (by simp))
    (fun ν => ((hb.1 i ν).contDiffAt hn).differentiableAt (by simp)) μ
  have h2 := hasDerivAt_gradient π g L (B := fun s : ℝ => B + s • b)
    (fun s => isConnection_line hB hb s)
    (fun j ν => ((hB.1 j ν).comp contDiffOn_snd fun p hp => hp.2).add
      (contDiffOn_fst.smul ((hb.1 j ν).comp contDiffOn_snd fun p hp => hp.2))) 0 hx μ
  have h0 : B + (0 : ℝ) • b = B := by
    funext j y ν
    exact (congrArg (B j y ν + ·) (FlatModel.zero_smul_end _)).trans (add_zero _)
  rw [hv, h0] at h2
  refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
  · simp [extendedHessian, covDeriv, pderiv]
  · simp [vectorField, FlatModel.gradient_nil_eq]

end InstantonWeb

end
