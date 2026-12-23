/-
The graph of a planar handlebody with one more handle.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchRaise
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchTree

/-!
# The graph with a loop round a new hole

The loop round the new hole is taken with its ends raised beside the hole, in the surface without
the centre of the hole.

## Main definitions and results

* `FurtherTheorems.GraphLikeBasis.holeGraph`: the graph.
* `FurtherTheorems.GraphLikeBasis.isLoopAdded_holeGraph`,
  `FurtherTheorems.GraphLikeBasis.isClosedLollipopTree_holeGraph`: it is a lollipop tree without
  univalent vertices.
* `FurtherTheorems.GraphLikeBasis.exists_of_mem_pointSurface_holeGraph`: where it lies.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE g : ℕ} {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE} {h : Fin nE × Bool}
  {ρ : F → ℝ} {X : ℝ × ℝ → F} (hs : IsArchSite G h ρ X)

theorem support_raised_subset : (archGraph hs.comp_archRaise).support ⊆ punctured (X (3, 0)) := by
  have h1 := support_archGraph_subset hs.comp_archRaise
  rwa [comp_apply, archRaise_centre] at h1

/-- The graph with a loop round the new hole, in the surface without the centre of the hole. -/
def holeGraph : Skein.StripGraph (punctured (X (3, 0))) nV (nE + 1) :=
  (archGraph hs.comp_archRaise).restrictOpens _ (support_raised_subset hs)

/-- The new graph has one more loop. -/
theorem isLoopAdded_holeGraph : IsLoopAdded G h (holeGraph hs) :=
  ⟨hs.card_eq_one_iff, fun e => congrFun (archGraph_ends_castSucc hs.comp_archRaise e),
    archGraph_ends_last hs.comp_archRaise⟩

/-- **The new graph is a lollipop tree without univalent vertices.** -/
theorem isClosedLollipopTree_holeGraph [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    (hG : IsGraphLikeTree G loop) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    WRT.IsClosedLollipopTree (holeGraph hs) (addLoop loop) := by
  have key : ∀ {q : F} (hq : (X ∘ archRaise) (3, 0) = q)
      (hU : (archGraph hs.comp_archRaise).support ⊆ punctured q),
      WRT.IsClosedLollipopTree ((archGraph hs.comp_archRaise).restrictOpens (punctured q) hU)
        (addLoop loop) := by
    rintro q rfl hU
    exact hs.comp_archRaise.isClosedLollipopTree o hG hρ hc h0
  exact key (congrArg X archRaise_centre) _

/-- The new graph consists of the old one and of a part of the chart at some distance from the
centre of the hole. -/
theorem exists_of_mem_pointSurface_holeGraph {x : punctured (X (3, 0))}
    (hx : x ∈ (holeGraph hs).pointSurface) : (x : F) ∈ G.pointSurface ∨
      ∃ p : ℝ × ℝ, X p = x ∧ -(3 / 2) ≤ p.2 ∧ 53 / 50 ≤ (p.1 - 3) ^ 2 + p.2 ^ 2 := by
  have h1 : x ∈ (holeGraph hs).support := by
    refine hx.imp (fun h => ?_) id
    obtain ⟨v, -, hv⟩ := mem_iUnion₂.1 h
    exact mem_iUnion.2 ⟨v, hv⟩
  rw [holeGraph, Skein.StripGraph.support_restrictOpens, mem_preimage, support_archGraph] at h1
  rcases h1 with h1 | ⟨p, hp, hpx⟩
  · exact Or.inl h1
  · refine Or.inr ⟨archRaise p, hpx, ?_⟩
    rcases hp with hp | hp
    · exact ⟨by linarith [(archRaise_mem_of_archDisc hp).2.1, (archStep_mem (archRaise p).1).1],
        le_archRaise hp.2.2⟩
    · refine ⟨(archRaise_mem_of_archStrip hp).2.1, le_archRaise ?_⟩
      rw [image_archStrip] at hp
      exact hp.2.1

end FurtherTheorems.GraphLikeBasis
