/-
The equation that a connection in the Verlinde bundle imposes on its operators.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Deformation
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.ParameterDerivative
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothStructure
import Canon.QuantumRep.SUn.HitchinFlatness

/-!
# The equation of a connection in the Verlinde bundle

If `∇̂ᵗ - u` takes smooth sections of the Verlinde bundle into the bundle, then the values of `u` on
the values of smooth sections satisfy the derivative of the equation of holomorphic sections.

## Main result

* `FurtherProofs.HitchinFlatness.satisfiesDeformationEquation_of_preservesFibres`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs.HitchinFlatness

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- A smooth section of the Verlinde bundle is smooth along paths. -/
theorem contMDiff_along {k : ℕ+} {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × IrrTotal Q => S (c q.1) q.2 :=
  (hS.2.2 (fun σ _ => c σ) ⟨fun σ => ⟨fun _ => hc.1 σ, fun _ _ _ => contDiff_const⟩, fun _ => hc,
    fun x i j => (hc.2 x i j).comp contDiff_fst⟩).comp
      (((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)

/-- **The operators of a connection in the Verlinde bundle** take the values of smooth sections to
smooth solutions of the derivative of the equation of holomorphic sections. -/
theorem satisfiesDeformationEquation_of_preservesFibres {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
      (fun h hh => Q.verlindeFibre k h hh) markingVelocity u (Q.IsSmoothVerlindeSection k))
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    u (c t) (markingVelocity c t) (S (c t)) ∈ Q.smoothSections k ∧
      ∀ p, SatisfiesDeformationEquation (Q.dproj p)
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p)) (Q.cov k (S (c t)) p)
        (Q.cov k (u (c t) (markingVelocity c t) (S (c t))) p) := by
  have hs := contMDiff_along hS hc
  set S' : IrrTotal Q → ℂ := fun p => deriv (fun τ => S (c τ) p) t with hS'
  have hd : ∀ p, HasDerivAt (fun τ => S (c τ) p) (S' p) t := fun p =>
    ((contMDiff_iff_contDiff.1 (hs.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))))
      |>.differentiable (by simp) t).hasDerivAt
  have hSm : S' ∈ Q.smoothSections k :=
    ⟨(contMDiff_fderiv_param hs (1 : ℝ)).comp (contMDiff_const.prodMk contMDiff_id),
      fun a p q e => (((hd q).mul_const _).congr_of_eventuallyEq (.of_forall fun τ =>
        ((hS.1 _ (hc.1 τ)).1.2 a p q e).symm)).unique (hd p)⟩
  have hD := hu S hS c hc t
  have e : u (c t) (markingVelocity c t) (S (c t)) =
      S' - derivSubOperator markingVelocity u S c t := funext fun p => (sub_sub_cancel _ _).symm
  rw [e]
  refine ⟨sub_mem hSm hD.1, fun p w w' w'' hw' hw'' => ?_⟩
  have h1 := satisfiesDeformationEquation_deriv hc t (s := fun τ => S (c τ)) (s' := S')
    (fun τ => hS.1 _ (hc.1 τ)) p
    (fun v => (hasDerivAt_mfderiv_param (hs (t, p)) v).add ((hd p).const_mul _))
    (fun X => (hasDerivAt_complexStructure hc t _ X).differentiableAt) w w' w'' hw' hw''
  have h2 : Q.cov k (derivSubOperator markingVelocity u S c t) p w' =
      Complex.I * Q.cov k (derivSubOperator markingVelocity u S c t) p w := hD.2.1 p w w' hw'
  rw [cov_sub hSm hD.1, cov_sub hSm hD.1]
  linear_combination h1 - h2

end FurtherProofs.HitchinFlatness
