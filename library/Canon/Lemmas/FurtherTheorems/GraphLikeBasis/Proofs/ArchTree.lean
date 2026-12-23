/-
The graph with one more loop is a closed lollipop tree.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchRetract
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchFactors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Puncture

/-!
# The graph with one more loop is a lollipop tree

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.isLoopAdded`: the incidences of the new graph.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.isClosedLollipopTree`: it is a lollipop tree without
  univalent vertices in the surface with one more hole.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.IsArchSite

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F} (hs : IsArchSite G h ρ X)
include hs

/-- The new graph has one more loop. -/
theorem isLoopAdded : IsLoopAdded G h ((archGraph hs).restrictOpens (punctured (X (3, 0)))
    (support_archGraph_subset hs)) :=
  ⟨hs.card_eq_one_iff, fun e => congrFun (archGraph_ends_castSucc hs e), archGraph_ends_last hs⟩

/-- **The new graph is a lollipop tree without univalent vertices.** -/
theorem isClosedLollipopTree (o : Manifold.Orientation (𝓡 2) F) (hG : IsGraphLikeTree G loop)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    WRT.IsClosedLollipopTree ((archGraph hs).restrictOpens (punctured (X (3, 0)))
      (support_archGraph_subset hs)) (addLoop loop) := by
  obtain ⟨hT, hg⟩ := hG.isLollipopTree_and_pos hs.card_eq_one_iff
  exact ⟨nonempty_homeomorph_punctured o hT.1 _,
    hs.isDeformationRetract_archGraph hT.2.1 hρ hc h0,
    hs.isLoopAdded.isClosedLollipopShape hT.2.2 hg⟩

end FurtherTheorems.GraphLikeBasis.IsArchSite
