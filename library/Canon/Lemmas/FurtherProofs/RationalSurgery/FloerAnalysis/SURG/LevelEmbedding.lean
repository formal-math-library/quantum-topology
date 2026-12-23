/-
The level of a collar as a smoothly embedded surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift

/-!
# The level of a collar

The level zero of an injective collar, precomposed with a diffeomorphism of a compact surface, is
a smooth embedding of that surface in the three-manifold.

## Main results

* `FloerAnalysis.Surgery.isSmoothEmbedding_level_comp`: the embedding.
-/

open scoped Manifold ContDiff Topology
open Set Function FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

/-- **The level of a collar is a smooth surface** in the manifold. -/
theorem isSmoothEmbedding_level_comp {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] {S : Type*}
    [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {C : X × ℝ → M} (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ (level C ∘ Φ) := by
  have hi : Injective (level C) := fun x y e => congrArg Prod.fst (hinj e)
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    ((contMDiff_level hC).comp Φ.contMDiff) (hi.comp Φ.injective) fun x => ?_
  rw [mfderiv_comp x ((contMDiff_level hC).mdifferentiable (by simp) _)
    (Φ.contMDiff.mdifferentiable (by simp) _)]
  intro a b hab
  apply (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  erw [show Diag.level C = C ∘ fun y : X => (y, (0 : ℝ)) from rfl,
    mfderiv_comp (Φ x) (hC.mdifferentiable (by simp) _)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)] at hab
  have h1 := ((hC (Φ x, (0 : ℝ))).mfderivToContinuousLinearEquiv (by simp)).injective hab
  erw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id,
    mfderiv_const] at h1
  exact congrArg Prod.fst h1

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
