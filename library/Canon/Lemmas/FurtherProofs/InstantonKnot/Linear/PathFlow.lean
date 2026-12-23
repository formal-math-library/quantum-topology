/-
The spectral flow of a path of operators which are regular on a dense space.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.SmoothFlow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Path

/-!
# The spectral flow of a path of regular operators

Let operators with compact resolvent differ by bounded terms which depend continuously on the time,
and let them be regular on a dense space of vectors.  Their spectral flow on this space is the flow
between the ends of the path.  If the path has limits without kernel, then the flow over long
intervals is that from the one limit to the other.

## Main results

* `FurtherProofs.InstantonKnot.isSpectralFlow_of_path`: the flow over an interval.
* `FurtherProofs.InstantonKnot.eventually_isSpectralFlow`: the flow over long intervals.
-/

open Set Filter Module
open scoped Topology
open FarTopology.InstantonClosed SpectralFlow SpectralFlow.CompactResolvent

namespace FurtherProofs.InstantonKnot

variable {X 𝓗 S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] {j A : X →L[ℝ] 𝓗} (hA : CompactResolvent j A) {ι : S →ₗᵢ[ℝ] 𝓗}
  (hι : DenseRange ι) {J : S → X} (hJ : ∀ u, j (J u) = ι u) {K : ℝ → 𝓗 →L[ℝ] 𝓗}
  (hK : Continuous K) (hs : ∀ t, K t ∈ symmOps 𝓗) {T : ℝ → End ℝ S}
  (hT : ∀ t, RegularOperator (T t)) (h : ∀ t u, perturbed j A (K t) (J u) = ι (T t u))

include hA hι hJ hK hs hT h

/-- **The flow over an interval** is the flow between the ends. -/
theorem isSpectralFlow_of_path {a b : ℝ} (hab : a ≤ b) :
    IsSpectralFlow (fun t => (T t).toPMap ⊤) a b (boundedFlow j A (K a) (K b)) := by
  have hcont : ∀ t ∈ Icc a b, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Icc a b] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖) := fun t _ ε hε => by
    filter_upwards [(Metric.tendsto_nhds.1 (hK.tendsto t) ε hε).filter_mono nhdsWithin_le_nhds]
      with s hs' v
    have h1 : ι (T s v - T t v) = (K s - K t) (ι v) := by
      rw [map_sub, ← h, ← h, perturbed_apply, perturbed_apply, hJ, _root_.sub_apply,
        add_sub_add_left_eq_sub]
    rw [dist_eq_norm] at hs'
    rw [← ι.norm_map, h1]
    refine ((K s - K t).le_opNorm _).trans ?_
    rw [ι.norm_map]
    exact mul_le_mul hs'.le (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hε.le
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_of_regularOperator hab LinearMap.id
    Function.injective_id (D := fun t => (T t).toPMap ⊤) (fun _ _ _ => (Submodule.map_id _).symm)
      (fun t _ => hT t) hcont
  have h1 := isSpectralFlow_path (S := perturbed j A) convex_symmOps
    (continuous_perturbed j A).continuousOn (fun p hp => compactResolvent_perturbed hA hp) hab
    hK.continuousOn fun t _ => hs t
  rwa [boundedFlow, h1.unique (hn.map_of_eigenspace_eq ι.toLinearMap ι.injective fun t μ =>
    MonopoleKnot.eigenspace_toPMap_eq_map ι hι hJ (compactResolvent_perturbed hA (hs t)) (hT t)
      (h t) μ)]

/-- **The flow over long intervals** of a path with limits without kernel is the flow between the
limits. -/
theorem eventually_isSpectralFlow {L L' : 𝓗 →L[ℝ] 𝓗} (hL : L ∈ symmOps 𝓗) (hL' : L' ∈ symmOps 𝓗)
    (hm : Tendsto K atBot (𝓝 L)) (hp : Tendsto K atTop (𝓝 L'))
    (hi : Function.Injective (perturbed j A L)) (hi' : Function.Injective (perturbed j A L')) :
    ∀ᶠ R in atTop, IsSpectralFlow (fun t => (T t).toPMap ⊤) (-R) R (boundedFlow j A L L') := by
  have hloc {M M' : 𝓗 →L[ℝ] 𝓗} (hM : M ∈ symmOps 𝓗) (hM' : M' ∈ symmOps 𝓗)
      (hi : Function.Injective (perturbed j A M')) {g : ℝ → ℝ}
      (hg : Tendsto (fun t => K (g t)) atTop (𝓝 M')) :
      ∀ᶠ R in atTop, boundedFlow j A M (K (g R)) = boundedFlow j A M M' :=
    (tendsto_nhdsWithin_iff.2 ⟨hg, .of_forall fun t => hs (g t)⟩).eventually
      (eventually_segmentFlow_eq (S := perturbed j A) convex_symmOps
        (continuous_perturbed j A).continuousOn (fun p hp => compactResolvent_perturbed hA hp) hM
        hM' hi)
  filter_upwards [hloc hL hL hi (hm.comp tendsto_neg_atTop_atBot), hloc hL hL' hi' hp,
    eventually_ge_atTop 0] with R h1 h2 hR
  have h3 := boundedFlow_add hA hL (hs (-R)) (hs R)
  rw [h1, boundedFlow_self hA hL, zero_add, h2] at h3
  rw [← h3]
  exact isSpectralFlow_of_path hA hι hJ hK hs hT h (neg_le_self hR)

end FurtherProofs.InstantonKnot
