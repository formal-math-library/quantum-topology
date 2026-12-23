import Canon.Bridge.Proofs.Heegaard.Tunnel.SaddleParam
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Laws
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Critical points and derivatives along fields

A local diffeomorphism carries critical points of a composite to critical points, and the
derivative of a smooth function along a smooth field is smooth.

## Main results

* `FurtherProofs.DInvariant.SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff`: critical
  points.
* `FurtherProofs.DInvariant.SmallFacts.contMDiff_differential_apply`: the derivative along a
  field.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.SmallFacts

/-- A point is critical for a composite with a local diffeomorphism exactly when its image is
critical. -/
theorem isCriticalPoint_comp_isLocalDiffeomorphAt_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {φ : M → N} {g : N → ℝ} {x : M}
    (hφ : IsLocalDiffeomorphAt I J ∞ φ x) (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x)) :
    Canon.IsCriticalPoint I (g ∘ φ) x ↔ Canon.IsCriticalPoint J g (φ x) := by
  have hd := hφ.mdifferentiableAt (by simp)
  have hc : mfderiv I 𝓘(ℝ, ℝ) (g ∘ φ) x = (mfderiv J 𝓘(ℝ, ℝ) g (φ x)).comp (mfderiv I J φ x) :=
    mfderiv_comp x hg hd
  have hs : Function.Surjective (mfderiv I J φ x) := by
    have h := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective
    rwa [← ContinuousLinearEquiv.coe_coe, hφ.mfderivToContinuousLinearEquiv_coe] at h
  refine ⟨fun h => ⟨hg, ?_⟩, fun h => ⟨hg.comp x hd, ?_⟩⟩
  · ext v
    obtain ⟨u, rfl⟩ := hs v
    exact DFunLike.congr_fun (hc.symm.trans h.2) u
  · rw [hc, h.2]
    exact ContinuousLinearMap.zero_comp _

/-- The derivative of a smooth function along a smooth vector field is smooth. -/
theorem contMDiff_differential_apply {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {V : M → EuclideanSpace ℝ (Fin n)} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x) :=
  (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp
    ((hf.contMDiff_tangentMap le_rfl).comp hV)

end FurtherProofs.DInvariant.SmallFacts

end
