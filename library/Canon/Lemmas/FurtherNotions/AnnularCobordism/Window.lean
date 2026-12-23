/-
Windows are open embeddings and may be composed with diffeomorphisms.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Windows

Windows are open embeddings and may be composed with diffeomorphisms of space.

## Main results

* `FurtherNotions.AnnularCobordism.IsWindow.isOpenEmbedding`
* `FurtherNotions.AnnularCobordism.IsWindow.comp_of_inverse`
-/

open Set Function Topology
open scoped ContDiff

namespace FurtherNotions.AnnularCobordism

/-- A window is an open embedding. -/
theorem IsWindow.isOpenEmbedding {O : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e) :
    IsOpenEmbedding e := by
  refine .of_continuous_injective_isOpenMap he.contDiff.continuous he.injective
    (isOpenMap_iff_nhds_le.2 fun q => ?_)
  have hb := he.bijective_fderiv q
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofBijective (fderiv ℝ e q)
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hs : HasStrictFDerivAt e (L : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) q :=
    he.contDiff.contDiffAt.hasStrictFDerivAt (by simp)
  exact (hs.map_nhds_eq_of_equiv).ge

/-- A window may be composed with a diffeomorphism of space. -/
theorem IsWindow.comp_of_inverse {O : Set (ℂ × ℝ)} {e f g : ℂ × ℝ → ℂ × ℝ} (he : IsWindow O e)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgf : LeftInverse g f) (hfg : RightInverse g f) :
    IsWindow O (e ∘ f) where
  contDiff := he.contDiff.comp hf
  injective := he.injective.comp hgf.injective
  bijective_fderiv q := by
    have df := hf.differentiable (by simp)
    have dg := hg.differentiable (by simp)
    have h1 : (fderiv ℝ g (f q)).comp (fderiv ℝ f q) = .id ℝ _ := by
      rw [← fderiv_comp q (dg _) (df q), hgf.comp_eq_id, fderiv_id]
    have h2 : (fderiv ℝ f q).comp (fderiv ℝ g (f q)) = .id ℝ _ := by
      have h3 := fderiv_comp (f q) (df (g (f q))) (dg (f q))
      rwa [hfg.comp_eq_id, fderiv_id, hgf q, eq_comm] at h3
    rw [fderiv_comp q (he.contDiff.differentiable (by simp) _) (df q)]
    exact (he.bijective_fderiv _).comp ⟨HasLeftInverse.injective ⟨_, DFunLike.congr_fun h1⟩,
      HasRightInverse.surjective ⟨_, DFunLike.congr_fun h2⟩⟩
  range_subset := (range_comp_subset_range f e).trans he.range_subset

end FurtherNotions.AnnularCobordism
