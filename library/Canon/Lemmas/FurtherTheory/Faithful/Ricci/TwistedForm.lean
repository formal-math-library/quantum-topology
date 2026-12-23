/-
Twisted one-forms among the matrix families on the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AdjointFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kernel

/-!
# Twisted one-forms of a family

A family of matrices over a parameter space and the half-plane is differentiated along the
half-plane by restriction to the fibres, and the holomorphic families with the law of change of a
one-form are the twisted forms.

## Main results

* `FurtherTheory.Faithful.cderiv_conj_barVector`: the derivative along the half-plane.
* `FurtherTheory.Faithful.isAdjointDifferential_of_moebius`: twisted forms.
-/

open Complex Set
open FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The derivative `∂/∂z` is that of the restriction to a fibre. -/
theorem cderiv_conj_barVector {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : E × ℂ → V} {s : E} {z : ℂ}
    (hf : DifferentiableAt ℝ f (s, z)) :
    cderiv (conjVector (barVector E)) f (s, z) = dz (fun w => f (s, w)) z := by
  have h : ∀ v, fderiv ℝ (fun w => f (s, w)) z v = fderiv ℝ f (s, z) (0, v) := fun v => by
    have e := (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right s z)).fderiv
    exact (DFunLike.congr_fun e v).trans (by simp)
  rw [← (cderiv_eq_dz (fun w => f (s, w)) z).1, cderiv, cderiv, h, h, conjVector, barVector]
  simp

/-- A holomorphic family of matrices of trace zero with the law of change of a one-form under the
marked generators is a twisted form. -/
theorem isAdjointDifferential_of_moebius {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (ht : ∀ z ∈ upperHalfPlaneSet, (f z).trace = 0)
    (hm : ∀ x, ∀ z ∈ upperHalfPlaneSet, deriv (moebius (markedGenerator h x)) z •
      f (moebius (markedGenerator h x) z) =
        ρ.holonomy (FreeGroup.of x) * f z * star (ρ.holonomy (FreeGroup.of x))) :
    IsAdjointDifferential h ρ f := by
  refine ⟨fun i j z hz => ?_, fun z => ht z z.im_pos, fun x z => ?_⟩
  · exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i
      j)).differentiableAt.comp_differentiableWithinAt z (hf z hz)
  · rw [← hm x z z.im_pos, coe_markedGenerator_smul, (hasDerivAt_moebius _ z.im_pos).deriv]
    rfl

end FurtherTheory.Faithful

end
