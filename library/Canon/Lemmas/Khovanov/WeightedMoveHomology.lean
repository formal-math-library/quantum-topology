/-
Every weighted move between bounded codes keeps the annular homology.
-/
import Canon.Lemmas.Khovanov.ReductionBound
import Canon.Lemmas.Khovanov.WeightedChainHomology
import Canon.Lemmas.Khovanov.WeightedCodeMoves
import Canon.Lemmas.Khovanov.WeightedCodeTriangle

/-!
# Weighted moves and chains of reductions

## Main results

* `Reidemeister.WeightedMove.homologyEquiv`: each of the five kinds of weighted moves keeps the
  homology of bounded codes.
* `Reidemeister.Markers.ReducedChain.homologyEquiv`: a chain of moves between reductions of
  marked codes keeps the homology, as these reductions are bounded.
-/

namespace Reidemeister

open WeightedCode

variable {R : Type*} [CommRing R]

/-- **A weighted move between bounded codes keeps the annular homology.** -/
theorem WeightedMove.homologyEquiv {G₀ G : WeightedCode ℤ} (h : WeightedMove G₀ G)
    (h₀ : G₀.IsBounded) (hb : G.IsBounded) : HomologyEquiv R G G₀ := by
  cases h with
  | gauge G hG ω L hL φ s hnxt hflip => exact (move_gauge G hG ω L hL φ s hnxt hflip).2 hb
  | relabel G hG ω L hL e hG' hL' => exact (move_map G hG ω L hL e hG' hL').2 hb
  | kink G₀ hG₀ G hG ω L hL f x u hu hz hL₀ h hf =>
    exact homologyEquiv_kink G₀ hG₀ G hG ω L hL f x u hu hz hL₀ h hf hb h₀
  | bigon G₀ hG₀ G hG ω L hL f x y par hs hu hl hzu hzl hL₀ h hf =>
    exact (move_bigon G₀ hG₀ G hG ω L hL f x y par hs hu hl hzu hzl hL₀ h hf hb).2
  | triangle G hG ω L hL x y z dT dM dB ht hz hG' =>
    exact homologyEquiv_triangle G hG ω L hL ht hz hG' h₀ hb

/-- **A chain of reductions keeps the annular homology.** -/
theorem Markers.ReducedChain.homologyEquiv {Λ : Type*} [DecidableEq Λ] {μ : Markers Λ}
    {a b : WeightedCode ℤ} (h : μ.ReducedChain a b) (ha : a.IsBounded) : HomologyEquiv R a b :=
  (homologyEquiv_of_boundedChain (fun _ _ hm => hm.homologyEquiv) (Relation.EqvGen.mono
    (p := fun G₀ G => WeightedMove G₀ G ∧ G₀.IsBounded ∧ G.IsBounded)
    (fun _ _ hs => ⟨hs.1, hs.2.1.isBounded, hs.2.2.isBounded⟩) _ _ h)).2 ha

end Reidemeister
