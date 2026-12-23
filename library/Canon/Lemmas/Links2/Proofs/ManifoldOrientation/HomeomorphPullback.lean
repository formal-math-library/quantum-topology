/-
Orientations pulled back along a homeomorphism.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.HomeomorphPullbackIntegral
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Orientations pulled back along a homeomorphism

The source of a homeomorphism `e : M' ≃ₜ M` onto a manifold is a manifold with the charts of `M`
composed with `e`.  In the proofs an orientation of `M` is read at the corresponding points of `M'`,
because the tangent spaces at corresponding points are equal.  Officially orientations are pulled
back along maps with bijective differential.

## Main results

* `Published2.Links.ManifoldOrientation.orientationPullback_eq_comap`: the two pull-backs agree.
-/

open Module
open scoped Manifold

noncomputable section

namespace Published2.Links.ManifoldOrientation

universe u v v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type v'} [TopologicalSpace M'] (e : M' ≃ₜ M)

/-- The differential of the homeomorphism is bijective for the pulled-back charts. -/
theorem bijective_mfderiv_pullback (x : M') :
    letI := e.chartedSpacePullback (H := H)
    Function.Bijective (mfderiv I I e x) := by
  let _ := e.chartedSpacePullback (H := H)
  have h := e.mfderiv_pullback_self I x
  exact (congrArg (fun f : E →L[ℝ] E => Function.Bijective f) h).mpr Function.bijective_id

/-- **Orientations pulled back along a homeomorphism.**  With the charts pulled back along a
homeomorphism onto a manifold, the orientation of the proofs is the official pull-back along the
homeomorphism, for every orientation of the manifold. -/
theorem orientationPullback_eq_comap [FiniteDimensional ℝ E] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    e.orientationPullback I o =
      o.comap e (e.contMDiff_pullback I 1) (bijective_mfderiv_pullback I e) := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  exact Manifold.Orientation.eq_comap_of_preserves _ _ fun x => ⟨LinearEquiv.refl ℝ E,
    fun v => (DFunLike.congr_fun (e.mfderiv_pullback_self I x) v).symm,
    Orientation.congr_refl_apply (o.toFun (e x))⟩

end Published2.Links.ManifoldOrientation
