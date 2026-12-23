/-
Slit functions are carried by diffeomorphisms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Raise
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Defs
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HandleCalculus.GoodSide.Surgery

/-!
# Moved slit functions

## Main results

* `FurtherProofs.ContactClass.IsSlitFunction.comp_diffeomorph`: a slit function composed with a
  diffeomorphism is a slit function.
-/

noncomputable section

open Set Function Filter Canon HandleCalculus
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

/-- Off the slit the argument agrees near a point with a smooth function on the plane. -/
private theorem exists_arg_eq {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ θ =ᶠ[𝓝 w] Complex.arg := by
  obtain ⟨r, hr, hrw⟩ := Metric.isOpen_iff.1 Complex.isOpen_slitPlane w hw
  let b : ContDiffBump w := ⟨r / 3, r / 2, by linarith, by linarith⟩
  refine ⟨fun z => b z * z.arg, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : z ∈ tsupport b
    · rw [b.tsupport_eq] at hz
      exact b.contDiff.contDiffAt.mul (Manifold.contDiffAt_arg
        (hrw (Metric.closedBall_subset_ball (half_lt_self hr) hz)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
  · filter_upwards [b.eventuallyEq_one] with z hz
    rw [hz, Pi.one_apply, one_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : M → ℂ}

/-- A slit function composed with a diffeomorphism is a slit function. -/
theorem IsSlitFunction.comp_diffeomorph (h : IsSlitFunction W) (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    IsSlitFunction (W ∘ φ) := by
  have hφ := fun x => φ.isLocalDiffeomorph x
  have hW := fun x => (h.contMDiff x).mdifferentiableAt (by simp)
  have hd := fun x => (φ.contMDiff x).mdifferentiableAt (by simp)
  have hsur : ∀ x, Surjective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x =>
    (φ.mfderivToContinuousLinearEquiv (by simp) x).surjective
  have hcr : ∀ x, W (φ x) ∈ Complex.slitPlane →
      IsCriticalPoint (𝓡 3) (fun y => ((W ∘ φ) y).arg) x →
      IsCriticalPoint (𝓡 3) (fun y => (W y).arg) (φ x) := fun x hx =>
    (MorseTransfer.isCriticalPoint_comp_iff (hφ x)
      (((Manifold.contDiffAt_arg (n := ∞) hx).contMDiffAt.comp _ (h.contMDiff _)).mdifferentiableAt
        (by simp))).1
  refine ⟨h.contMDiff.comp φ.contMDiff, fun x hx => ?_, fun x hx h0 => ?_, fun x hx hc =>
    IsNondegenerateCriticalPoint.comp_isLocalDiffeomorphAt (hφ x)
      (h.nondegenerate _ hx (hcr x hx hc)), fun x hx hc => ?_⟩
  · intro w
    obtain ⟨v, hv⟩ := h.surjective _ hx w
    obtain ⟨u, rfl⟩ := hsur x v
    exact ⟨u, (mfderiv_comp_apply x (hW _) (hd x) u).trans hv⟩
  · refine h.regular _ hx (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := hsur x v
    have h1 := mfderiv_comp_apply (g := fun y => (W y).im) x
      (Complex.imCLM.differentiableAt.mdifferentiableAt.comp (φ x) (hW _)) (hd x) u
    exact h1.symm.trans (DFunLike.congr_fun h0 u)
  · obtain ⟨θ, hθ, he⟩ := exists_arg_eq hx
    have h1 : (θ ∘ W) =ᶠ[𝓝 (φ x)] fun y => (W y).arg :=
      h.contMDiff.continuous.continuousAt.eventually he
    have h2 : (θ ∘ W) ∘ φ =ᶠ[𝓝 x] fun y => ((W ∘ φ) y).arg :=
      φ.continuous.continuousAt.eventually h1
    exact (h.neg_iff _ hx (hcr x hx hc)).trans (((isLowCritical_iff_of_eventuallyEq h1).symm.trans
      (isLowCritical_comp_iff' (hφ x) (hθ.contMDiff.comp h.contMDiff)).symm).trans
        (isLowCritical_iff_of_eventuallyEq h2))

end FurtherProofs.ContactClass
