/-
Tangent vectors of the boundary under local diffeomorphisms.
-/
import Canon.Manifold.PointsInward
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Tangent vectors of the boundary under local diffeomorphisms

## Main result

* `FurtherTheorems.FibredClass.exists_mfderiv_eq`: the vectors tangent to the boundary at the image of
  a point under a local diffeomorphism are the images of those at the point.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- A vector tangent to the boundary at the image of a point under a local diffeomorphism is the
image of a vector tangent to the boundary at the point. -/
theorem exists_mfderiv_eq {p : M → N} (hp : IsLocalDiffeomorph I I ∞ p) {x : M}
    {w : TangentSpace I (p x)} (hw : w ∈ Manifold.boundaryTangentSpace I (p x)) :
    ∃ v ∈ Manifold.boundaryTangentSpace I x, mfderiv I I p x v = w := by
  suffices h : Manifold.boundaryTangentSpace I (p x) ≤
      (Manifold.boundaryTangentSpace I x).map (mfderiv I I p x).toLinearMap from h hw
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ε, hε, c, hc, hcb, hc0, rfl⟩
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hnhds : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds h0.1 h0.2
  let q := (hp x).localInverse
  have hcc : ContinuousAt c 0 := (hc.continuousOn.continuousAt hnhds)
  have hqo : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ q.source :=
    hcc.eventually ((hp x).localInverse_open_source.mem_nhds
      (hc0 ▸ (hp x).localInverse_mem_source))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hqo.and hnhds)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hqc : ContMDiffOn 𝓘(ℝ) I ∞ (q ∘ c) (Ioo (-δ) δ) :=
    (hp x).contmdiffOn_localInverse.comp (hc.mono fun t ht => (hball t ht).2)
      fun t ht => (hball t ht).1
  have hpq : ∀ t ∈ Ioo (-δ) δ, p (q (c t)) = c t := fun t ht =>
    (hp x).localInverse_right_inv (hball t ht).1
  have hd0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hq0 : q (c 0) = x := by
    rw [hc0]
    exact (hp x).localInverse_left_inv (hp x).localInverse_mem_target
  refine ⟨mfderiv 𝓘(ℝ) I (q ∘ c) 0 (1 : ℝ), Submodule.subset_span ⟨δ, hδ, q ∘ c, hqc,
    fun t ht => ?_, hq0, rfl⟩, ?_⟩
  · rw [← IsLocalDiffeomorph.preimage_boundary (by simp) hp]
    show p (q (c t)) ∈ I.boundary N
    rw [hpq t ht]
    exact hcb t (hball t ht).2
  · have h1 : MDifferentiableAt 𝓘(ℝ) I (q ∘ c) 0 :=
      ((hqc 0 hd0).contMDiffAt (Ioo_mem_nhds hd0.1 hd0.2)).mdifferentiableAt (by simp)
    have h2 : HasMFDerivAt 𝓘(ℝ) I c 0
        ((mfderiv I I p ((q ∘ c) 0)).comp (mfderiv 𝓘(ℝ) I (q ∘ c) 0)) :=
      (((hp.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp 0
        h1.hasMFDerivAt).congr_of_eventuallyEq
          (eventually_of_mem (Ioo_mem_nhds hd0.1 hd0.2) fun t ht => (hpq t ht).symm)
    have h3 : ∀ y, y = x → ∀ u : E, (show E from mfderiv I I p x u) = mfderiv I I p y u := by
      rintro _ rfl u
      rfl
    exact (h3 _ hq0 _).trans (congrArg (fun L : ℝ →L[ℝ] E => L 1) h2.mfderiv).symm

end FurtherTheorems.FibredClass
