/-
The transport of connections as a map into the Lie group itself.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Holonomy
import Canon.Lemmas.Geometry.Manifold.LoopGroup.TransportPath
import Canon.Lemmas.WittenVolume.LieDictionary

/-!
# Transport into the group

For a faithful unitary representation `ι` of a compact Lie group `G` the transports of connections
with values in the Lie algebra of the image come from unique elements of `G`, which depend smoothly
on the connection.

## Main results

* `LoopGauge.exists_groupTransport`: the transport into `G`.
-/

open Filter Function Topology SobolevCircle Set
open scoped ContDiff Manifold

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {T : ℝ} [hT : Fact (0 < T)]
  {s : ℝ} {𝔤 : Submodule ℝ A}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {ι : G →* A} (hι : Continuous ι) (hinj : Injective ι)
  (hu : ∀ g, ι g ∈ unitary A)
  (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))

include hι hinj hu h𝔤

/-- **The transport into the group.** -/
theorem exists_groupTransport (hs : 1 / 2 < s) :
    ∃ H : ℝ → Vec 𝔤 (s - 1) → G,
      (∀ t a, ι (H t a) = transport T hs (Vec.map 𝔤.subtypeL a) t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ContMDiff 𝓘(ℝ, Vec 𝔤 (s - 1)) 𝓘(ℝ, E) ∞ (H t)) ∧
      (∀ a, Continuous fun t => H t a) ∧ ∀ a, H 0 a = 1 := by
  choose H hH using fun t a => transport_subtype_mem (T := T) hι hu h𝔤 hs a t
  refine ⟨H, fun t a => (hH t a).symm, fun t ht a => ?_, fun a => ?_, fun a => hinj ?_⟩
  · refine WittenVolume.contMDiffAt_of_contDiffAt_repComp (E := E) hι hinj
      (((contDiff_transport hι hinj hu h𝔤 hs ht).contDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun b => (hH t b).symm))
  · refine (hι.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff.2 ?_
    exact (continuous_transport hs (Vec.map 𝔤.subtypeL a)).congr fun t => hH t a
  · rw [← hH 0 a, transport_zero, map_one]

end LoopGauge
