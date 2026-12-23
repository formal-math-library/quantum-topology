/-
Injective immersions of a finite-dimensional space in itself are smooth embeddings.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Injective immersions between spaces of the same dimension

A smooth injective map of a finite-dimensional normed space into itself whose derivative is
injective at every point is an open map by the inverse function theorem, so it is a smooth
embedding, although the space is not compact.
-/

open scoped Manifold ContDiff

namespace Published3.Links

/-- A smooth injective map of a finite-dimensional space in itself with injective derivatives is a
smooth embedding. -/
theorem isSmoothEmbedding_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ ∞ f) (hinj : Function.Injective f)
    (h : ∀ x, Function.Injective (fderiv ℝ f x)) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f := by
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hf.contMDiff fun x => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact h x
  · have : CompleteSpace E := FiniteDimensional.complete ℝ E
    refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous hinj
      (isOpenMap_of_hasStrictFDerivAt_equiv (f' := fun x => (LinearEquiv.ofInjectiveEndo
        (fderiv ℝ f x : E →ₗ[ℝ] E) (h x)).toContinuousLinearEquiv) fun x => ?_)).isEmbedding
    exact hf.contDiffAt.hasStrictFDerivAt (by simp)

end Published3.Links
