/-
Vector fields pushed forward by local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vector fields pushed forward by local diffeomorphisms

## Main result

* `Published3.contMDiffAt_of_push`: a vector field pushed forward by a local diffeomorphism is
  smooth.
-/

open Filter Topology Manifold
open scoped ContDiff

namespace Published3

/-- A vector field pushed forward by a local diffeomorphism is smooth. -/
theorem contMDiffAt_of_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J ∞ P]
    {e : P → W} (he : IsLocalDiffeomorph J I ∞ e) {V : ∀ p : P, TangentSpace J p}
    (hV : ContMDiff J J.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle J P))
    {v : ∀ w : W, TangentSpace I w} {p : P} (h : ∀ᶠ q in 𝓝 p, v (e q) = mfderiv J I e q (V q)) :
    ContMDiffAt I I.tangent ∞ (fun w => (⟨w, v w⟩ : TangentBundle I W)) (e p) := by
  have h1 : ContMDiff J I.tangent ∞
      ((tangentMap J I e) ∘ fun p => (⟨p, V p⟩ : TangentBundle J P)) :=
    (he.contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hV
  refine (h1.contMDiffAt.comp (e p) (he p).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  have h2 : Tendsto (he p).localInverse (𝓝 (e p)) (𝓝 p) := by
    have h3 := (he p).localInverse_contMDiffAt.continuousAt.tendsto
    rwa [(he p).localInverse_left_inv (he p).localInverse_mem_target] at h3
  filter_upwards [(he p).localInverse.open_source.mem_nhds (he p).localInverse_mem_source,
    h2.eventually h] with w hw hw'
  conv_lhs => rw [← (he p).localInverse_right_inv hw]
  rw [hw']
  rfl

end Published3
