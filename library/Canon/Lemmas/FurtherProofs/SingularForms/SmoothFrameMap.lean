/-
Pull-backs of smooth frames of adjoint bundles.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothFrame

/-!
# Pull-backs of smooth frames

Frames in which a connection extends smoothly, and frames which differ by a smooth function, can be
pulled back along smooth maps between manifolds of the same dimension.

## Main results

* `FurtherProofs.InstantonKnot.IsSmoothFrame.comp`: frames.
* `FurtherProofs.InstantonKnot.HasSmoothChange.comp`: their differences.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {α : (x : M) → TangentSpace I x →L[ℝ] ℍ[ℝ]} {α' : (y : N) → TangentSpace I' y →L[ℝ] ℍ[ℝ]}
  {D : Set M} {D' : Set N} {r s : M → automorphisms} {r' s' : N → automorphisms} {f : N → M} {y : N}

/-- Smooth frames can be pulled back. -/
theorem IsSmoothFrame.comp (L : E ≃L[ℝ] E') (hr : IsSmoothFrame α D r (f y))
    (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt I' I ∞ f z) (h : ∀ᶠ z in 𝓝 y, z ∈ D' →
      f z ∈ D ∧ r' =ᶠ[𝓝 z] r ∘ f ∧ α' z = (α (f z)).comp (mfderiv I' I f z)) :
    IsSmoothFrame α' D' r' y := by
  obtain ⟨e, b, hr⟩ := hr
  refine ⟨fun z => L (e (f z)),
    fun w => (b (L.symm w)).comp (L.symm : E' →L[ℝ] E), ?_⟩
  filter_upwards [hf, h, hf.self_of_nhds.continuousAt.eventually hr] with z hz h1 ⟨he, hb, h2⟩
  refine ⟨L.contDiff.contMDiff.contMDiffAt.comp z (he.comp z hz), ?_, fun hzD => ?_⟩
  · refine ContDiffAt.clm_comp ?_ contDiffAt_const
    refine ContDiffAt.comp (g := b) _ ?_ L.symm.contDiff.contDiffAt
    rwa [L.symm_apply_apply]
  · obtain ⟨h3, h4, h5⟩ := h1 hzD
    have h6 := ((L : E →L[ℝ] E').hasMFDerivAt.comp z
      (((he.mdifferentiableAt (by simp)).hasMFDerivAt).comp z
        (hz.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
    refine IsFrameChange.congr (r := fun z => r (f z)) ?_ h4
    rw [h5]
    convert (h2 h3).comp hz using 1
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (fun T => b (L.symm (L (e (f z)))) (L.symm (T v))) h6).trans ?_
    rw [L.symm_apply_apply]
    exact congrArg (b (e (f z))) (L.symm_apply_apply _)

/-- Smooth differences of frames can be pulled back. -/
theorem HasSmoothChange.comp (h : HasSmoothChange I D r s (f y))
    (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt I' I ∞ f z) (h' : ∀ᶠ z in 𝓝 y, z ∈ D' →
      f z ∈ D ∧ r' z = r (f z) ∧ s' z = s (f z)) : HasSmoothChange I' D' r' s' y := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g ∘ f, ?_⟩
  filter_upwards [hf, h', hf.self_of_nhds.continuousAt.eventually hg] with z hz h1 ⟨h2, h3⟩
  refine ⟨fun q => (h2 q).comp z hz, fun hzD => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h1 hzD
  rw [h5, h6, h3 h4]
  rfl

end FurtherProofs.InstantonKnot
