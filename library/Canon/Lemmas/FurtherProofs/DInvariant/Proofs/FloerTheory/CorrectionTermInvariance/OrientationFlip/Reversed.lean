import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.BordismPresentation.Generation.Morse.Existence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.CobordismBordism
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTermInvariance.OrientationFlip.Flip

/-!
# Reversing the orientation of a cobordism

A Morse function of a cobordism is constant on each end and has finitely many critical points, all
interior, so every `Spin^c` structure has a companion for the reversed orientation with the same
restrictions to the two ends.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance.exists_spinC_neg_restrictsTo`: the
  companion structure. -/

open scoped Manifold ContDiff

open Manifold FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance

open _root_.FloerTheory.CorrectionTermInvariance

open FurtherProofs.DInvariant

variable {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  {Y₂ : Type} [TopologicalSpace Y₂] [T2Space Y₂] [CompactSpace Y₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
  {t₁ : Manifold.VectorFieldClass (𝓡 3) Y₁} {t₂ : Manifold.VectorFieldClass (𝓡 3) Y₂}

omit [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The differential of a function kills the vectors of a piece on which it is constant. -/
theorem differential_mfderiv_eq_zero {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {f : W → ℝ}
    (hf : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f) {g : Y → W} (hg : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ g) {c : ℝ}
    (hc : ∀ y, f (g y) = c) (y : Y) (v : TangentSpace (𝓡 3) y) :
    differential f (g y) (mfderiv (𝓡 3) (𝓡∂ 4) g y v) = 0 := by
  have h := (mfderiv_comp (I'' := 𝓘(ℝ, ℝ)) y (hf.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))).symm
  rw [show f ∘ g = fun _ => c from funext hc, mfderiv_const] at h
  exact congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L v) h

/-- **A cobordism with the reversed orientation has a structure with the same restrictions to the
two ends.** -/
theorem exists_spinC_neg_restrictsTo {oW : Manifold.Orientation (𝓡∂ 4) W} {j : Y₁ ⊕ Y₂ → W}
    (hW : Manifold.IsOrientedCobordism o₁ o₂ oW j) (s : SpinCStructure oW)
    (hs₁ : RestrictsTo o₁ (j ∘ Sum.inl) s t₁) (hs₂ : RestrictsTo o₂ (j ∘ Sum.inr) s t₂) :
    ∃ s' : SpinCStructure (-oW),
      RestrictsTo o₁ (j ∘ Sum.inl) s' t₁ ∧ RestrictsTo o₂ (j ∘ Sum.inr) s' t₂ := by
  let M : BordismB.ClosedOrientedManifold 3 := { carrier := Y₁, orientation := o₁ }
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := Y₂, orientation := o₂ }
  obtain ⟨c, hc, hci, hc0, hrev⟩ := exists_collar (M := M) (N := N) hW
  obtain ⟨f, hf, -⟩ :=
    BordismPresentation.exists_isMorseFunctionOn (bordismOfCollar hW hc hci hc0 hrev)
  obtain ⟨ε, hε, hfin⟩ := hf.inCollar
  obtain ⟨ε', hε', hfout⟩ := hf.outCollar
  obtain ⟨s', hs'⟩ := exists_spinC_neg s hf.contMDiff hf.finite_criticalPoints
    fun _ hx => hf.isInteriorPoint hx
  refine ⟨s',
    hs' _ o₁ _ _ (differential_mfderiv_eq_zero hf.contMDiff hs₁.1.1 (c := 0) fun x => ?_) hs₁,
    hs' _ o₂ _ _ (differential_mfderiv_eq_zero hf.contMDiff hs₂.1.1 (c := 1) fun x => ?_) hs₂⟩
  · show f (j (Sum.inl x)) = 0
    rw [← hc0 (Sum.inl x)]
    exact (hfin (halfLineMk 0, x) (by simpa [halfLineMk] using hε)).trans (by simp [halfLineMk])
  · show f (j (Sum.inr x)) = 1
    rw [← hc0 (Sum.inr x)]
    exact (hfout (halfLineMk 0, x) (by simpa [halfLineMk] using hε')).trans (by simp [halfLineMk])

end FurtherProofs.DInvariant.FloerTheory.CorrectionTermInvariance
