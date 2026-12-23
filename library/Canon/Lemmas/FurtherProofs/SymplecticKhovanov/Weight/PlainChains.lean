/-
Chains of discs without poles in the suspension of a larger manifold.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Breaking
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices

/-!
# Chains of discs without poles

The discs of the suspension of a larger manifold that have no pole lie in the manifold itself, where
a compact set contains them all.  So every sequence of them has a subsequence that converges to a
chain of discs.

## Main results

* `SeidelSmith.isChainLimit_of_forall_dist`: chains in another metric.
* `SeidelSmith.IsComparison.hasChains`: **chains of discs without poles**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- **Chains in other metrics.**  Convergence to a chain in a set `K` does not depend on the metric,
if points of `K` that are near each other in the first metric are so in the second one. -/
theorem isChainLimit_of_forall_dist {Y W W' : Type*} [PseudoMetricSpace W] [PseudoMetricSpace W']
    {e : Y → W} {e' : Y → W'} {K : Set Y}
    (he : ∀ ε > 0, ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist (e a) (e b) < δ → dist (e' a) (e' b) < ε)
    {f : ℕ → ℝ × ℝ → Y} {m : ℕ} {p : Fin (m + 1) → Y} {v : Fin m → ℝ × ℝ → Y} {c : ℕ → Fin m → ℝ}
    (hf : ∀ n z, f n z ∈ K) (hp : ∀ i, p i ∈ K) (hv : ∀ i z, v i z ∈ K)
    (h : IsChainLimit (fun n z => e (f n z)) m (e ∘ p) (fun i z => e (v i z)) c) :
    IsChainLimit (fun n z => e' (f n z)) m (e' ∘ p) (fun i z => e' (v i z)) c where
  gap := h.gap
  tendsto i R ε hε := by
    obtain ⟨δ, hδ, hK⟩ := he ε hε
    exact (h.tendsto i R δ hδ).mono fun n hn z hz => hK _ (hf _ _) _ (hv _ _) (hn z hz)
  end_bot i ε hε := by
    obtain ⟨δ, hδ, hK⟩ := he ε hε
    exact (h.end_bot i δ hδ).imp fun R hR z hz => hK _ (hv _ _) _ (hp _) (hR z hz)
  end_top i ε hε := by
    obtain ⟨δ, hδ, hK⟩ := he ε hε
    exact (h.end_top i δ hδ).imp fun R hR z hz => hK _ (hv _ _) _ (hp _) (hR z hz)
  neck ε hε := by
    obtain ⟨δ, hδ, hK⟩ := he ε hε
    exact (h.neck δ hδ).imp fun R hR => hR.mono fun n hn j z hz h1 h2 =>
      hK _ (hf _ _) _ (hp _) (hn j z hz h1 h2)

/-- On a compact set the metric of an embedding controls every continuous map. -/
theorem exists_forall_dist_of_isEmbedding {Y W W' : Type*} [TopologicalSpace Y] [MetricSpace W]
    [PseudoMetricSpace W'] {e : Y → W} (he : Topology.IsEmbedding e) {e' : Y → W'}
    (he' : Continuous e') {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b ∈ K, dist (e a) (e b) < δ → dist (e' a) (e' b) < ε := by
  have hS : IsCompact (K ×ˢ K ∩ {q : Y × Y | ε ≤ dist (e' q.1) (e' q.2)}) :=
    (hK.prod hK).inter_right (isClosed_le continuous_const (by fun_prop))
  have hc := he.continuous
  rcases (K ×ˢ K ∩ {q : Y × Y | ε ≤ dist (e' q.1) (e' q.2)}).eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun a ha b hb _ => not_le.1 fun h =>
      h0.subset (show (a, b) ∈ _ from ⟨⟨ha, hb⟩, h⟩)⟩
  obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne
    (f := fun q : Y × Y => dist (e q.1) (e q.2)) (by fun_prop)
  refine ⟨dist (e q.1) (e q.2), dist_pos.2 fun h => ?_, fun a ha b hb hab => not_le.1 fun h =>
    hab.not_ge (isMinOn_iff.1 hmin (a, b) ⟨⟨ha, hb⟩, h⟩)⟩
  have h1 : ε ≤ dist (e' q.1) (e' q.2) := hq.2
  rw [he.injective h, dist_self] at h1
  exact h1.not_gt hε

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {L V : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {deg : ℝ → M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}

/-- **The discs without poles** of the total space converge up to breaking. -/
theorem IsComparison.hasChains
    (hC : IsComparison J (fun _ => id) L V deg (restrictPath (Prod.map j id) A))
    (hj : IsChartExtension (Fin d → ℂ) j) {W : Type*} [MetricSpace W] {e : X × PlanePair → W}
    (he : Continuous e) (x z : X × PlanePair) :
    HasChains (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A e x z
      {u | IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x z u ∧
        ∀ ζ, (u ζ).1 ∈ range j} := by
  intro u hu
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  obtain ⟨i, hi⟩ : ∃ i : C(M × PlanePair, X × PlanePair), ⇑i = Prod.map j id :=
    ⟨⟨_, hj'.isOpenEmbedding.continuous⟩, rfl⟩
  rw [← hi] at hC hj'
  have hα : i '' restingSet L = restingSet (j '' L) := by rw [hi, image_restingSet]
  have hβ : i '' movingSet (fun _ => id) V = movingSet (fun _ => id) (j '' V) := by
    rw [hi, image_movingSet]
  have hJ := hj'.intertwinesPaths_restrictPath (A := A)
  obtain ⟨x, -, rfl⟩ := hα.ge (hu 0).1.left_mem.1
  obtain ⟨z, -, rfl⟩ := hα.ge (hu 0).1.right_mem.1
  choose w hw hwu using fun n => exists_isDiscBetween_of_range hj' hJ hα hβ (hu n).1 fun ζ => by
    obtain ⟨m, hm⟩ := (hu n).2 ζ
    exact ⟨(m, (u n ζ).2), by rw [hi]; exact Prod.ext hm rfl⟩
  obtain ⟨E, _, _, _, e₀, θ, gα, gβ, K, hE⟩ := hC.exists_isConfinedPair
  obtain ⟨k, hk, m, p, v, c, hx, hz, hv, hlim⟩ := hE.exists_chain hw
  have hK : ∀ {a b u}, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V)
      (restrictPath i A) a b u → ∀ y, u y ∈ K := fun h =>
    hE.mem_of_disc _ h.left_mem _ h.right_mem _ h.isWhitneyDisk h.isHolomorphicDisk
  have hK' : ∀ {a b u}, IsDiscBetween (restingSet L) (movingSet (fun _ => id) V)
      (restrictPath i A) a b u → ∀ y, stripForm u y ∈ K := fun {a b u} h y => by
    rw [stripForm, diskExtension]
    split_ifs <;> exact hK h _
  have hp : ∀ l, p l ∈ K := Fin.lastCases
    (by rw [hz, ← (hw 0).isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl]; exact hK (hw 0) _)
    fun l => by
      rw [← (hv l).1.isWhitneyDisk.1 ⟨-Complex.I, by simp⟩ rfl]
      exact hK (hv l).1 _
  refine ⟨k, hk, m, i ∘ p, fun l => i.comp (v l), c, congrArg i hx, congrArg i hz,
    fun l => ⟨?_, ?_⟩, ?_⟩
  · rw [← hα, ← hβ]
    refine isDiscBetween_of_isWhitneyDisk ((isWhitneyDisk_comp_iff hj'.isOpenEmbedding.injective).2
      ?_) ((isHolomorphicDisk_comp_iff hj'.isSmoothEmbedding hJ).2 (hv l).1.isHolomorphicDisk)
    rw [preimage_image_eq _ hj'.isOpenEmbedding.injective,
      preimage_image_eq _ hj'.isOpenEmbedding.injective]
    exact (hv l).1.isWhitneyDisk
  · exact (hv l).2.imp fun a => Exists.imp fun b => hj'.isOpenEmbedding.injective.ne
  · have h1 := isChainLimit_of_forall_dist (fun ε hε => exists_forall_dist_of_isEmbedding
      hE.isClosedEmbedding.isEmbedding (he.comp i.continuous) hE.isCompact hε)
      (fun n => hK' (hw (k n))) hp (fun l => hK' (hv l).1) hlim
    have hc : ∀ w, stripForm (i.comp w) = i ∘ stripForm w := fun w =>
      funext fun _ => MaslovTransport.diskExtension_comp i w _
    simpa only [← hwu, hc, Function.comp_def] using h1

end SeidelSmith
