/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Composition
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Join
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PortionForm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Extends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Joins

/-!
# Composites of coloured cobordisms as composed upright graphs

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.IsComposite.exists_composition`: the upright graph of the
  composite is composed of those of both coloured cobordisms.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N L : LabelledSurface S φ} {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L}
  {W : GraphCobordism M L}

/-- **The composite of coloured cobordisms** is composed of them as an upright graph, for some maps
and all readings. -/
theorem IsComposite.exists_composition (H : W₀.IsComposite W₁ W) (h₀ : W₀.IsStraight)
    (h₁ : W₁.IsStraight) (h : W.IsStraight) :
    ∃ (g₀ : W₀.Rep) (g₁ : W₁.Rep) (g : W.Rep),
      ∀ (r₀ : ((W₀.straightened g₀).withMap (W₀.straightRep g₀)).Reading)
        (r₁ : ((W₁.straightened g₁).withMap (W₁.straightRep g₁)).Reading)
        (r : ((W.straightened g).withMap (W.straightRep g)).Reading),
        Nonempty (((W₀.straightened g₀).form (h₀.isUprightAt g₀) r₀).Composition
          ((W₁.straightened g₁).form (h₁.isUprightAt g₁) r₁)
            ((W.straightened g).form (h.isUprightAt g) r)) := by
  obtain ⟨f, F, hf, hI, hF, hs, ht⟩ := H
  obtain ⟨w₀, hw₀⟩ := exists_colouringIso_straighten (P := W₀.withMap F.g₀) (Q := W.withMap F.g)
    F.isPart₀ F.colouringIso₀
  obtain ⟨w₁, hw₁⟩ := exists_colouringIso_straighten (P := W₁.withMap F.g₁) (Q := W.withMap F.g)
    F.isPart₁ F.colouringIso₁
  refine ⟨F.g₀, F.g₁, F.g, fun r₀ r₁ r => ⟨{
    toComposition := composition F (h₀.isUprightAt _) (h₁.isUprightAt _) (h.isUprightAt _) hf hI hs
      ht
    isoLeft := portionIso (W₀ := W₀.straightened F.g₀) (W := W.straightened F.g)
      (j := ⟨F.j₀, F.isClosedEmbedding₀.continuous⟩) F.contMDiff₀ F.isClosedEmbedding₀.injective
      F.isPreserving₀ (h₀.isUprightAt _) (h.isUprightAt _) r₀ r w₀
    isoRight := portionIso (W₀ := W₁.straightened F.g₁) (W := W.straightened F.g)
      (j := ⟨F.j₁, F.isClosedEmbedding₁.continuous⟩) F.contMDiff₁ F.isClosedEmbedding₁.injective
      F.isPreserving₁ (h₁.isUprightAt _) (h.isUprightAt _) r₁ r w₁
    colour_inl := compIso_colourIso_inl (hs.straighten hw₀ _ (fun m h _ => F.g₀.2.1 ⟨m, h⟩) _
      fun m h _ => F.g.2.1 ⟨m, h⟩) _ _ _ _ _ r₀ r
    colour_inr := compIso_colourIso_inr (ht.straighten hw₁ _ (fun m h _ => F.g₁.2.2 ⟨m, h⟩) _
      fun m h _ => F.g.2.2 ⟨m, h⟩) _ _ _ _ _ r₁ r
    join n := F.join (W₀.target.tip n)
    range_join := ?_
    exists_hom_eq n := ?_ }⟩⟩
  · ext c
    refine ⟨?_, fun hc => ?_⟩
    · rintro ⟨n, rfl⟩
      exact join_notMem_range F _
    · obtain ⟨c' | a, hc'⟩ := F.bijective_coupon.2 c
      · exact (hc ⟨c', hc'⟩).elim
      · obtain ⟨n, rfl⟩ := W₀.target.tip.surjective a
        exact ⟨n, hc'⟩
  obtain ⟨q, ⟨γ'⟩⟩ := (straighten (W.withMap F.g)).exists_track (.inr (F.join (W₀.target.tip n)))
  have hn : upsideDown W.graph (F.join (W₀.target.tip n)) = !N.sign n :=
    (upsideDown_join F _).trans (congrArg not ((W₀.target.tip_snd n).trans (beq_true _)))
  obtain ⟨b, E, H₀, H₁, hT⟩ := hn ▸ isJoin_straightened F hf hF hw₀ hw₁ n γ'
  rw [Bool.not_not] at H₁
  refine ⟨_, joinIso (Q := (straighten (W.withMap F.g)).toMappedGraph) r.frame (h.isUprightAt _) E,
    fun i => ?_, fun i => ?_, ?_⟩
  · exact H₀.compIso_joinIso (P := (straighten (W₀.withMap F.g₀)).toMappedGraph)
      (Q := (straighten (W.withMap F.g)).toMappedGraph)
      (j := ⟨F.j₀, F.isClosedEmbedding₀.continuous⟩) r.frame (h.isUprightAt _) r₀.frame F.contMDiff₀
      F.isClosedEmbedding₀.injective F.isPreserving₀ (h₀.isUprightAt _) _ i
  · exact H₁.compIso_joinIso (P := (straighten (W₁.withMap F.g₁)).toMappedGraph)
      (Q := (straighten (W.withMap F.g)).toMappedGraph)
      (j := ⟨F.j₁, F.isClosedEmbedding₁.continuous⟩) r.frame (h.isUprightAt _) r₁.frame F.contMDiff₁
      F.isClosedEmbedding₁.injective F.isPreserving₁ (h₁.isUprightAt _) _ i
  · exact hT.hom_eq (Q := (straighten (W.withMap F.g)).toMappedGraph) r.frame (h.isUprightAt _) E
      r.colour_mem

end FurtherTheorems.GraphHQFT.GraphCobordism

end
