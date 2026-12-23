import Canon.Manifold.PointsInward
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The differential of a diffeomorphism on the tangent bundle

## Main results

* `Published2.LasagnaImage.injective_tangentMap`: the differential of a diffeomorphism is injective
  on the tangent bundle.
* `Published2.LasagnaImage.tangentMap_mem_boundaryTangentSpace`: it carries vectors tangent to the
  boundary to such vectors.
-/

open scoped Manifold ContDiff

namespace Published2.LasagnaImage

variable {E H M E' H' M' E'' H'' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H''] {J : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace N] [ChartedSpace H'' N] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')

/-- The differential of the inverse of a diffeomorphism is inverse to its differential. -/
theorem tangentMap_symm_tangentMap (p : TangentBundle I M) :
    tangentMap I' I Φ.symm (tangentMap I I' Φ p) = p := by
  rw [← tangentMap_comp_at p (Φ.symm.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) _),
    (funext Φ.symm_apply_apply : ⇑Φ.symm ∘ ⇑Φ = id), tangentMap_id]
  rfl

/-- The differential of a diffeomorphism is injective on the tangent bundle. -/
theorem injective_tangentMap : Function.Injective (tangentMap I I' Φ) :=
  Function.LeftInverse.injective (tangentMap_symm_tangentMap Φ)

/-- The differential of a diffeomorphism carries an image of a tangent vector under the differential
of a map to its image under the differential of the composite map. -/
theorem tangentMap_mk {f : N → M} {s : N} (hf : MDifferentiableAt J I f s) (w : TangentSpace J s) :
    tangentMap I I' Φ ⟨f s, mfderiv J I f s w⟩ = ⟨Φ (f s), mfderiv J I' (Φ ∘ f) s w⟩ :=
  (tangentMap_comp_at ⟨s, w⟩ (Φ.mdifferentiable (by simp) _) hf).symm

/-- The differential of a diffeomorphism carries vectors tangent to the boundary to such vectors. -/
theorem tangentMap_mem_boundaryTangentSpace {v : TangentBundle I M}
    (hv : v.2 ∈ Manifold.boundaryTangentSpace I v.1) :
    (tangentMap I I' Φ v).2 ∈ Manifold.boundaryTangentSpace I' (tangentMap I I' Φ v).1 := by
  obtain ⟨x, w⟩ := v
  have hle : Manifold.boundaryTangentSpace I x ≤
      (Manifold.boundaryTangentSpace I' (Φ x)).comap (mfderiv I I' Φ x).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ε, hε, p, hp, hpb, rfl, rfl⟩
    have hp0 : MDifferentiableAt 𝓘(ℝ) I p 0 :=
      (hp.contMDiffAt (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)).mdifferentiableAt (by simp)
    refine Submodule.subset_span ⟨ε, hε, Φ ∘ p, Φ.contMDiff.comp_contMDiffOn hp, fun t ht => ?_,
      rfl, ?_⟩
    · exact (Φ.image_boundary (by simp)).subset ⟨p t, hpb t ht, rfl⟩
    · exact DFunLike.congr_fun (mfderiv_comp 0 (Φ.mdifferentiable (by simp) _) hp0) (1 : ℝ)
  exact hle hv

end Published2.LasagnaImage
