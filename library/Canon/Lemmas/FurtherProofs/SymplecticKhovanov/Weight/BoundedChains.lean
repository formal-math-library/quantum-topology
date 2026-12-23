/-
Breaking of holomorphic discs with common bounds.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.BoundedDiscs

/-!
# Chains of discs with common bounds

Holomorphic discs between two points whose strip forms stay in a compact set, with common bounds on
their energy and on each derivative, have a subsequence that converges to a chain of discs.  No
exact form has to tame the structures.

## Main results

* `SeidelSmith.exists_chain_of_isBoundedStrip`
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {x y : X} {A : ℝ}
  {C : ℕ → ℝ} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}

/-- **Compactness up to breaking.**  A sequence of discs between two points with common bounds has a
subsequence that converges to a chain of non-constant discs between them. -/
theorem exists_chain_of_isBoundedStrip [FiniteDimensional ℝ W] (hT : IsStraightPair (d := d) Tα Tβ)
    (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e) (hJ : IsTamedPath Tα Tβ J) (hK : IsCompact K)
    (hA : 0 ≤ A) (hu : ∀ n, IsDiscBetween Tα Tβ J x y (u n))
    (huK : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (u n) z ∈ K)
    (huC : ∀ n, IsBoundedStrip Tβ Tα e J A C (stripForm (u n))) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ) (p : Fin (m + 1) → X)
      (v : Fin m → C(closedBall (0 : ℂ) 1, X)) (c : ℕ → Fin m → ℝ),
      p 0 = x ∧ p (Fin.last m) = y ∧
      (∀ i, IsDiscBetween Tα Tβ J (p i.castSucc) (p i.succ) (v i) ∧ ∃ z z', v i z ≠ v i z') ∧
      IsChainLimit (fun n z => e (stripForm (u (j n)) z)) m (e ∘ p)
        (fun i z => e (stripForm (v i) z)) c := by
  have he := T.isClosedEmbedding.continuous
  have hJ' : ∀ (a : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ b ∈ (chartAt (Fin d → ℂ) a).target, Tendsto (fun p : ℕ × (Fin d → ℂ) =>
        chartCoeff (chartAt (Fin d → ℂ) a) (fun z => J z.1) (z, p.2)) (atTop ×ˢ 𝓝 b)
        (𝓝 (chartCoeff (chartAt (Fin d → ℂ) a) (fun z => J z.1) (z, b))) := fun a z hz b hb =>
    (((continuousOn_chartCoeff_pathFamily (P := fun _ : Unit => J) continuous_const
      (fun _ => hJ.1) (IsManifold.chart_mem_maximalAtlas a) z.2).comp
        (f := fun b : Fin d → ℂ => ((), (z.1, b))) (by fun_prop)
        fun b hb => ⟨mem_univ _, hz.1, hb⟩).continuousAt
          ((chartAt (Fin d → ℂ) a).open_target.mem_nhds hb)).tendsto.comp tendsto_snd
  obtain ⟨σ, m, p, w, c, hσ, hlim, hp, hw⟩ := exists_subseq_isChainLimit_of_mem T hK
    (J := fun _ => J) hJ' hJ.1.1 (fun a ha => hT.isTamedCorner hJ ha.symm) hA huC huK
    (x := fun _ => x) (y := fun _ => y) (fun n => (hu n).left_mem.symm)
    (fun n => (hu n).right_mem.symm) (fun n ε hε => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hu n).isWhitneyDisk
        ((he.tendsto x) (ball_mem_nhds (e x) hε))
      refine ⟨R, fun z hz => ?_⟩
      simpa using hR (x := (z.1, -z.2)) ⟨hz.1, mem_Ici.2 (le_neg.1 hz.2)⟩)
    fun n ε hε => by
      obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hu n).isWhitneyDisk
        ((he.tendsto y) (ball_mem_nhds (e y) hε))
      exact ⟨R, fun z hz => hR (x := z) hz⟩
  obtain ⟨j, hj, m, p, v, c, hp, hx, hy, hv, hlim⟩ := HasChainSubseq.exists_discs
    ⟨σ, m, p, w, c, hσ, fun j => (hp j).symm, hw, hlim⟩ T.isClosedEmbedding.isEmbedding
    hJ.1 fun n => (hu n).isWhitneyDisk
  refine ⟨j, hj, m, p, v, c, hx, hy, fun i => ⟨?_, (hv i).2⟩, hlim⟩
  obtain ⟨-, -, hW, -, hhol⟩ := (hv i).1
  exact ⟨hp _, hp _, hW, hhol⟩

end SeidelSmith
