/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reading
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Tracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.UprightColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cylinder

/-!
# Coloured cobordisms as upright graphs

A coloured cobordism with upright coupons is an upright graph between coloured surfaces, for a map
in its class and a system of tracks with its colours.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.form`: the upright graph between coloured surfaces.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ} (W : GraphCobordism M N)

/-- The surfaces in the manifold. -/
def place : C(M.M ⊕ N.M, W.space.W) :=
  W.space.ends.comp ⟨Sum.map W.source.toDiffeomorph W.target.toDiffeomorph,
    W.source.toDiffeomorph.continuous.sumMap W.target.toDiffeomorph.continuous⟩

theorem injective_place : Injective W.place :=
  W.space.injective_ends.comp
    (W.source.toDiffeomorph.injective.sumMap W.target.toDiffeomorph.injective)

theorem range_place : range W.place = (𝓡∂ (2 + 1)).boundary W.space.W :=
  (Surjective.range_comp (W.source.toDiffeomorph.surjective.sumMap
    W.target.toDiffeomorph.surjective) W.space.ends).trans W.space.range_ends

variable {W} (h : ∀ c, IsUprightAt W.graph c) (g : W.Rep)

/-- A coloured cobordism with upright coupons as an upright graph between marked surfaces. -/
def markedForm : UprightCobordism M N where
  space := W.space
  graph := UprightGraph.ofRibbonGraph h
  map := UprightGraph.ribbonMap (P := (W.withMap g).toMappedGraph) h
  place := W.place
  injective_place := W.injective_place
  range_place := W.range_place
  arcAt i := (W.freeEnds i).1
  tile_eq i q hq := by
    rw [← W.freeEnds_snd]
    rcases i with a | a
    exacts [W.source.tile_eq a q hq, W.target.tile_eq a q hq]
  exists_arcAt r e hr := by
    have hf : (r, e) ∈ range W.freeEnds := W.range_freeEnds.superset fun c top hc => by
      obtain ⟨he, i, hi⟩ := (UprightGraph.mem_legs_iff h).1 hc
      exact hr ⟨⟨c, i⟩, by rw [he, Bool.not_not]; exact hi⟩
    obtain ⟨i, hi⟩ := hf
    exact ⟨i, congrArg Prod.fst hi, (W.freeEnds_snd i).symm.trans (congrArg Prod.snd hi)⟩
  map_inl m _ := map_source g m
  map_inr m _ := map_target g m

variable {g} (r : (W.withMap g).Reading)

/-- The chosen track of a marked point, led to the start of the arc there. -/
theorem markTrack_trans (i : Marks M N) : (markTrack i).trans ((markedForm h g).tileClass i) =
    (GGraph.image g.1 (W.tipTrack i).track).trans
      (UprightGraph.startClass (P := (W.withMap g).toMappedGraph) h (W.freeEnds i).1) := by
  let κ := (markedForm h g).map.comp ((markedForm h g).graph.front (W.freeEnds i).1)
  let β := (W.graph.copyPath (.inl (W.freeEnds i).1) (RibbonGraph.endPlace (W.freeEnds i).2)
    RibbonGraph.centre).map g.1.1.1.continuous
  have h₁ : Path.Homotopic.Quotient.mk β =
      along κ (s := unitLevel (W.freeEnds i).2) (t := unitHalf) rfl rfl :=
    mk_eq_along _ _ _ (straight _ _) fun u => congrArg g.1.1.1 (Subtype.ext
      (congrArg (W.graph.arc _) (Prod.ext ((AffineMap.fst_lineMap _ _ _).trans
        (AffineMap.lineMap_same_apply _ _)) (Prod.ext (AffineMap.snd_lineMap _ _ _) rfl))))
  have key : ∀ {y y' z : X} (hy : y' = y) (τ : Path.Homotopic.Quotient x y)
      {s s' t : I} (hs' : s' = s) (hs : κ s = y') (hs₂ : κ s' = y) (ht : κ t = z),
      (τ.cast rfl hy).trans (along κ hs ht) = τ.trans (along κ hs₂ ht) := by
    rintro y _ z rfl τ s _ t rfl hs _ ht
    exact congrArg (Path.Homotopic.Quotient.trans · _) (Path.Homotopic.Quotient.cast_rfl_rfl τ)
  refine Eq.trans ?_ (congrArg (Path.Homotopic.Quotient.trans · _)
    (GGraph.image_trans g.1 (W.tipTrack i) _)).symm
  refine Eq.trans ?_ (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg₂ Path.Homotopic.Quotient.trans (image_tipTrack g i)
    (congrArg (Path.Homotopic.Quotient.trans · _) h₁)).symm
  refine Eq.trans ?_ (congrArg (Path.Homotopic.Quotient.trans _) (along_trans (κ := κ) _ _ _)).symm
  exact (key (map_freeEnds g i) (markTrack i) (s := unitLevel (W.freeEnds i).2) (t := 1)
    (congrArg unitLevel (W.freeEnds_snd i)).symm rfl ((markedForm h g).map_front i) rfl).symm

/-- **A coloured cobordism as an upright graph between coloured surfaces.** -/
def form : UprightBordism M N where
  toUprightCobordism := markedForm h g
  colouring := .ofSystem (P := (W.withMap g).toMappedGraph) h r.colour_mem r.hom
  colourIso i := (W.markIso i).symm ≪≫ r.frame.iso (W.tipTrack i).track _ (by
    refine Eq.trans ?_ (congrArg (quot φ · _) (markTrack_trans h i)).symm
    exact (quot_trans φ _ _ _).symm)

end FurtherTheorems.GraphHQFT.GraphCobordism

end
