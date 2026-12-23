/-
The disc theorem in the complex plane.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.Analysis.Complex.Isometry

/-!
# Discs in a region of the plane

Two positively oriented discs in a connected open subset of the complex plane correspond under a
diffeomorphism of the plane which fixes the points outside the subset.

## Main results

* `FurtherProofs.SingularDetection.exists_diffeomorph_eqOn_closedBall`
-/

open Set Function Metric Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

/-- A map read through a linear equivalence has the same Jacobian determinant. -/
theorem det_fderiv_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) {h : E → E} {x : F}
    (hh : DifferentiableAt ℝ h (L.symm x)) :
    (fderiv ℝ (L ∘ h ∘ L.symm) x).det = (fderiv ℝ h (L.symm x)).det := by
  have h1 : HasFDerivAt (L ∘ h ∘ L.symm)
      ((L : E →L[ℝ] F).comp ((fderiv ℝ h (L.symm x)).comp (L.symm : F →L[ℝ] E))) x :=
    L.hasFDerivAt.comp x (hh.hasFDerivAt.comp x L.symm.hasFDerivAt)
  rw [h1.fderiv]
  exact LinearMap.det_conj (fderiv ℝ h (L.symm x)).toLinearMap L.toLinearEquiv

/-- **The disc theorem in the complex plane.**  Two positively oriented discs in a connected open
set correspond on their closed unit discs under an orientation-preserving diffeomorphism of the
plane which fixes the points outside the set. -/
theorem exists_diffeomorph_eqOn_closedBall {W : Set ℂ} (hWo : IsOpen W) (hW : IsPreconnected W)
    {f f' : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f') (hi : Injective f)
    (hi' : Injective f') (hd : ∀ z, 0 < (fderiv ℝ f z).det) (hd' : ∀ z, 0 < (fderiv ℝ f' z).det)
    (hfW : ∀ z, f z ∈ W) (hfW' : ∀ z, f' z ∈ W) :
    ∃ g : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ z, 0 < (fderiv ℝ g z).det) ∧ (∀ z ∉ W, g z = z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, g (f z) = f' z := by
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let Lc : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := L.toContinuousLinearEquiv
  have key : ∀ {h : ℂ → ℂ}, ContDiff ℝ ∞ h → (∀ z, 0 < (fderiv ℝ h z).det) →
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Lc ∘ h ∘ Lc.symm) ∧
        (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
          (Lc ∘ h ∘ Lc.symm) := by
    intro h hh hdh
    have hdet : ∀ x, 0 < (fderiv ℝ (Lc ∘ h ∘ Lc.symm) x).det := fun x => by
      rw [det_fderiv_conj Lc (hh.differentiable (by simp) _)]
      exact hdh _
    refine ⟨fun x => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => ?_) ?_,
      Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
        Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet x)⟩
    · exact (Lc.contDiff.comp (hh.comp Lc.symm.contDiff)).contMDiff.contMDiffAt
    · rw [mfderiv_eq_fderiv]
      exact (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ (hdet x).ne').bijective
  obtain ⟨g, hgo, ⟨K, -, hKW, hK⟩, hg⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Manifold.Orientation.euclidean 2) (hWo.preimage Lc.symm.continuous)
    (Lc.symm.toHomeomorph.isPreconnected_preimage.2 hW)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (key hf hd).1
    (Lc.injective.comp (hi.comp Lc.symm.injective)) (key hf hd).2 (fun v => by simpa using hfW _)
    (key hf' hd').1 (Lc.injective.comp (hi'.comp Lc.symm.injective)) (key hf' hd').2
    (fun v => by simpa using hfW' _)
  refine ⟨(Lc.toDiffeomorph.trans g).trans Lc.symm.toDiffeomorph, fun z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · refine lt_of_lt_of_eq (Manifold.Orientation.det_pos_of_preservesAt_euclidean
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hgo _) (Lc z))) ?_
    exact (det_fderiv_conj Lc.symm (h := g) (x := z)
      (g.contMDiff.contDiff.differentiable (by simp) _)).symm
  · show Lc.symm (g (Lc z)) = z
    rw [hK _ fun h => hz (by simpa using hKW h), Lc.symm_apply_apply]
  · show Lc.symm (g (Lc (f z))) = f' z
    have := hg (Lc z) (by simpa [Lc] using hz)
    simp only [comp_apply, Lc.symm_apply_apply] at this
    rw [this, Lc.symm_apply_apply]

end FurtherProofs.SingularDetection

end
