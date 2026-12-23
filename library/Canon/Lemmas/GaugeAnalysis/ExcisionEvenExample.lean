/-
An excision whose component away from the tori meets every surface evenly.
-/
import Canon.Lemmas.TopologicalTheories.Excision.TorusAway
import Canon.Lemmas.GaugeAnalysis.ExcisionEvenPieces

/-!
# An even component away from the tori

The excision from three three-tori to two in which the third one carries two parallel circles as
link and two parallel arcs between them as `ω`.  Every surface there meets the link evenly and
every surface off the link meets `ω` evenly, so the non-integral condition fails, although a
surface off the link meets `ω`, and another surface meets `ω` an odd number of times.

## Main definitions

* `GaugeAnalysis.EvenExample.evenExample`: the excision.

## Main results

* `GaugeAnalysis.EvenExample.not_isNonIntegralAway_evenExample`: the condition fails.
* `GaugeAnalysis.EvenExample.meets_curve_evenExample`: a non-empty meeting with `ω` would not be
  enough.
* `GaugeAnalysis.EvenExample.meets_curve_odd_evenExample`: an odd meeting with `ω` of a surface
  through the link would not be enough.
-/

noncomputable section

namespace GaugeAnalysis.EvenExample

open scoped Manifold ContDiff Topology
open Set Topology InstantonFloer
open InstantonWeb (Coord)
open FarTopology.Excision FarTopology.Excision.TorusModel
open GaugeAnalysis.EvenCrossings

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair
attribute [local instance] isManifold_triple_one isManifold_triple

/-- Two three-tori with their circles, and a third with two circles joined by two arcs. -/
abbrev tripleEven : TwistedLink where
  Y := Triple
  orientation := pairOrientation.sum orientation
  link := Sum.inr '' TorusWink.link
  curve := Sum.inl '' pairAxis ∪ Sum.inr '' arcs
  isSmoothLink := isSmoothLink_inr_circles
  isLinkLocus := isLinkLocus_inl_union_inr isLinkLocus_pairAxis isLinkLocus_arcs

/-- The three-torus that results from the two, and the one with the two circles and arcs. -/
abbrev doubleEven : TwistedLink where
  Y := Pair
  orientation := orientation.sum orientation
  link := Sum.inr '' TorusWink.link
  curve := Sum.inl '' axis ∪ Sum.inr '' arcs
  isSmoothLink := isSmoothLink_inr_circles
  isLinkLocus := isLinkLocus_inl_union_inr isLinkLocus_axis isLinkLocus_arcs

/-- The excision that carries the third three-torus along. -/
def evenExample : TorusExcision tripleEven doubleEven where
  feet := {(1, 1)}
  collar := awayExample.collar
  collar' := awayExample.collar'
  cut := awayExample.cut
  uncut := awayExample.uncut
  odd_feet := by simp
  isCollarPair := isCollarPair_inl (X' := tripleEven) isCollarPair_collar Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (by simp) (notMem_empty _)) fun y => by simp
  isCollarPair' := isCollarPair_inl (X' := doubleEven) isCollarPair_collar' Sum.inl
    IsOpenEmbedding.inl ContMDiff.inl (fun y => preservesAt_inl _ _ y)
    (fun y => iff_of_false (by simp) (notMem_empty _)) fun y => by simp
  contMDiffOn_cut := awayExample.contMDiffOn_cut
  contMDiffOn_uncut := awayExample.contMDiffOn_uncut
  mapsTo_cut := awayExample.mapsTo_cut
  mapsTo_uncut := awayExample.mapsTo_uncut
  uncut_cut := awayExample.uncut_cut
  cut_uncut := awayExample.cut_uncut
  preserves_cut := awayExample.preserves_cut
  preserves_uncut := awayExample.preserves_uncut
  cut_neg := awayExample.cut_neg
  cut_pos := awayExample.cut_pos
  image_link := by
    show Sum.map cut id '' (Sum.inr '' TorusWink.link) = Sum.inr '' TorusWink.link
    rw [image_image]
    rfl
  cut_mem_curve_iff := by
    rintro (y | y) hy
    · have h : cut y ∈ axis ↔ y ∈ pairAxis :=
        torusExample.cut_mem_curve_iff y ((notMem_coreTori_inl_iff (Sum.inl y)).1 hy)
      show Sum.inl (cut y) ∈ Sum.inl '' axis ∪ Sum.inr '' arcs ↔
        Sum.inl y ∈ Sum.inl '' pairAxis ∪ Sum.inr '' arcs
      simpa using h
    · show Sum.inr y ∈ Sum.inl '' axis ∪ Sum.inr '' arcs ↔
        Sum.inr y ∈ Sum.inl '' pairAxis ∪ Sum.inr '' arcs
      simp

/-- The component of a point of the third three-torus is that torus. -/
theorem connectedComponent_inr (p : Torus) :
    connectedComponent (Sum.inr p : Triple) = range Sum.inr :=
  subset_antisymm
    (IsClopen.connectedComponent_subset ⟨isClosed_range_inr, isOpen_range_inr⟩ ⟨p, rfl⟩)
    (haveI := preconnectedSpace_torus
    (isPreconnected_range continuous_inr).subset_connectedComponent ⟨p, rfl⟩)

/-- **The non-integral condition fails**: there the link is met evenly by every surface, and `ω`
by every surface off the link. -/
theorem not_isNonIntegralAway_evenExample : ¬ evenExample.IsNonIntegralAway := fun h => by
  have : T2Space Triple := inferInstanceAs (T2Space tripleEven.Y)
  obtain ⟨S, hS, ⟨F, hF, hodd⟩ | ⟨hd, G, hG, hodd⟩⟩ :=
    h (Sum.inr (mk 1 1 1)) (disjoint_connectedComponent_inr _)
  · exact Nat.not_even_iff_odd.2 hodd
      (even_card_link ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective hF)
  · refine Nat.not_even_iff_odd.2 hodd
      (even_card_arcs ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective hG subset_union_right
        (fun x hx => ?_) hd)
    obtain ⟨q, hq⟩ := (connectedComponent_inr _).le (hS x.2)
    rcases (hG.mem_iff x).1 hx with ⟨p, -, hp⟩ | hp
    · exact absurd (hp.trans hq.symm) Sum.inl_ne_inr
    · exact hp

/-- Every component away from the tori has a surface off the link that meets `ω`. -/
theorem meets_curve_evenExample (y : Triple)
    (hy : Disjoint (connectedComponent y) evenExample.tori) :
    ∃ S ⊆ connectedComponent y, Disjoint S tripleEven.link ∧
      ∃ G, IsTransverseSurface tripleEven.curve S G ∧ G.Nonempty := by
  rcases y with y | p
  · exact absurd hy (not_disjoint_connectedComponent_inl y)
  · obtain ⟨S, G, hd, hG, hcard⟩ := exists_surface_two
    obtain ⟨G', hG', hcard'⟩ :=
      exists_surface_inr hG (C₁ := tripleEven.curve) fun q => by simp
    refine ⟨Sum.inr '' S, connectedComponent_inr p ▸ image_subset_range _ _,
      disjoint_image_of_injective Sum.inr_injective hd, G', hG', ?_⟩
    rw [← Finset.card_pos, hcard', hcard]
    norm_num

/-- Every component away from the tori has a surface that meets `ω` an odd number of times. -/
theorem meets_curve_odd_evenExample (y : Triple)
    (hy : Disjoint (connectedComponent y) evenExample.tori) :
    ∃ S ⊆ connectedComponent y, ∃ G, IsTransverseSurface tripleEven.curve S G ∧ Odd G.card := by
  rcases y with y | p
  · exact absurd hy (not_disjoint_connectedComponent_inl y)
  · obtain ⟨S, G, hG, hcard⟩ := exists_surface_one
    obtain ⟨G', hG', hcard'⟩ :=
      exists_surface_inr hG (C₁ := tripleEven.curve) fun q => by simp
    exact ⟨Sum.inr '' S, connectedComponent_inr p ▸ image_subset_range _ _, G', hG',
      by rw [hcard', hcard]; exact odd_one⟩

end GaugeAnalysis.EvenExample

end
