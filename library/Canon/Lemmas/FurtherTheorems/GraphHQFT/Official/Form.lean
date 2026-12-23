/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Inserted
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Form

/-!
# Refinements of coloured cobordisms as refinements of upright graphs

The map off a coloured cobordism is one off its refinement, and a homotopy that fixes the base
points of the surfaces leads to it from any map in the class of the refinement.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphCobordism.pulledForm`: the refinement as an upright graph, with the
  map of the coloured cobordism that is refined.
* `FurtherTheorems.GraphHQFT.GraphCobordism.refinementForm`: it refines the upright graph of the
  coloured cobordism.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- A comparison that is changed by an isomorphism over `1`. -/
theorem compIso_eq_of_one {Y Y' Z U U' : C} {a a' b c : G} (q : a = a')
    {f' : Y' ≅ (T.F a).obj U'} {κ : U' ≅ (T.F b).obj U} {E : Y' ≅ (T.F 1).obj Y}
    {f : Y ≅ (T.F c).obj U} {m : Y ≅ Z} {m' : Y' ≅ Z} (hm : m' = E ≪≫ T.unitIso.app Y ≪≫ m)
    {h : a * b = 1 * c} (H : T.compIso h f' κ = T.compIso rfl E f) (h' : a' * b = c)
    (e : (T.F a).obj U' = (T.F a').obj U') :
    T.compIso h' ((m'.symm ≪≫ f') ≪≫ eqToIso e) κ = m.symm ≪≫ f := by
  subst q hm
  have key : ∀ {d : G} (h₁ : a * b = d) (h₂ : 1 * c = d),
      T.compIso h₁ f' κ = T.compIso h₂ E f := by
    rintro _ _ rfl
    exact H
  have h₁ := congrArg Iso.hom ((key h' (one_mul c)).trans (T.one_compIso _ E f))
  ext
  simp [compIso, transIso] at h₁ ⊢
  rw [h₁]
  simp

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT.GraphCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ} {W W' : GraphCobordism M N}
  (F : FurtherTheorems.GraphHQFT.Refinement W.toXGraph W'.toXGraph)
  (Φ : F.ColouringIso W.colouring W'.colouring) (h₀ : Φ.Carries W.source W'.source)
  (h₁ : Φ.Carries W.target W'.target)

include h₀ h₁ in
theorem apply_place (m : M.M ⊕ N.M) : F.toDiffeomorph (W.place m) = W'.place m := by
  rcases m with m | m
  exacts [h₀.1 m, h₁.1 m]

theorem place_mem {m : M.M ⊕ N.M} (hm : m ∈ Sum.inl '' M.basepoints ∪ Sum.inr '' N.basepoints) :
    W.place m ∈ boundaryPoints W.space := by
  rcases hm with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · exact .inl ⟨_, W.source.image_basepoints ▸ ⟨p, hp, rfl⟩, rfl⟩
  · exact .inr ⟨_, W.target.image_basepoints ▸ ⟨p, hp, rfl⟩, rfl⟩

variable (h : ∀ c, IsUprightAt W.graph c) (h' : ∀ c, IsUprightAt W'.graph c) {g : W.Rep}
  {g' : W'.Rep} (r : (W.withMap g).Reading) (r' : (W'.withMap g').Reading)

/-- The homotopy from the map off the refinement to the map off the graph. -/
def pull : (W'.form h' r').map.Homotopy
    (FurtherTheorems.GraphHQFT.Refinement.pulled (P := (W.withMap g).toMappedGraph)
      (Q := (W'.withMap g').toMappedGraph) F h') :=
  FurtherTheorems.GraphHQFT.Refinement.pull (P := (W.withMap g).toMappedGraph)
      (Q := (W'.withMap g').toMappedGraph) F h'

theorem fixesPoints_pull : FixesPoints (W'.form h' r').place (pull F h' (g := g) r') :=
  ⟨fun p hp _ t => F.homotopy_apply g.1 g'.1 (place_mem (.inl ⟨p, hp, rfl⟩)) t,
    fun p hp _ t => F.homotopy_apply g.1 g'.1 (place_mem (.inr ⟨p, hp, rfl⟩)) t⟩

include h₀ h₁ in
theorem back_place {m : M.M ⊕ N.M} (hm : W'.place m ∈ W'.graph.supportᶜ) :
    (F.back ⟨W'.place m, hm⟩).1 = W.place m :=
  F.toDiffeomorph.injective ((F.coe_back _).trans (apply_place F Φ h₀ h₁ m).symm)

include h₀ h₁ in
theorem pulled_inl (m : M.Off) (hm : (W'.form h' r').place (.inl m.1) ∈
    (W'.form h' r').graph.supportᶜ) :
    FurtherTheorems.GraphHQFT.Refinement.pulled (P := (W.withMap g).toMappedGraph)
      (Q := (W'.withMap g').toMappedGraph) F h' ⟨(W'.form h' r').place (.inl m.1), hm⟩ =
        M.charMap.1 m :=
  (congrArg g.1.1.1 (Subtype.ext (back_place F Φ h₀ h₁ hm))).trans (map_source g m)

include h₀ h₁ in
theorem pulled_inr (m : N.Off) (hm : (W'.form h' r').place (.inr m.1) ∈
    (W'.form h' r').graph.supportᶜ) :
    FurtherTheorems.GraphHQFT.Refinement.pulled (P := (W.withMap g).toMappedGraph)
      (Q := (W'.withMap g').toMappedGraph) F h' ⟨(W'.form h' r').place (.inr m.1), hm⟩ =
        N.charMap.1 m :=
  (congrArg g.1.1.1 (Subtype.ext (back_place F Φ h₀ h₁ hm))).trans (map_target g m)

/-- The upright graph of the refinement with the map of the graph. -/
def pulledForm : UprightBordism M N :=
  (W'.form h' r').moved (pull F h' (g := g) r') (fixesPoints_pull F h' r')
    (pulled_inl F Φ h₀ h₁ h' r') (pulled_inr F Φ h₀ h₁ h' r')

theorem quot_tipTrack (i : Marks M N) :
    quot φ (GGraph.image g.1 (W.tipTrack i).track) (r.arcTrack (W.freeEnds i).1) =
      between φ (markTrack i) ((W.form h r).tileClass i)
        ((W.form h r).colouring.track ((W.form h r).arcAt i)) := by
  refine Eq.trans ?_ (congrArg (quot φ · _) (markTrack_trans h i)).symm
  exact (quot_trans φ _ _ _).symm

include h₀ h₁ h h' r r' in
theorem arc_freeEnds (i : Marks M N) : F.arc (W'.freeEnds i).1 = (W.freeEnds i).1 :=
  UprightCobordism.arc_arcAt (P := (W.form h r).toUprightCobordism)
    (P' := (W'.form h' r').toUprightCobordism) (F.toUpright h h') (apply_place F Φ h₀ h₁) i

include h₀ h₁ in
/-- The elements at a marked point in both graphs. -/
theorem between_tileClass_mul (i : Marks M N) :
    between φ (markTrack i) ((W'.form h' r').tileClass i)
        ((W'.form h' r').colouring.track ((W'.form h' r').arcAt i)) *
      (F.toUpright h h').arcElem (Refinement.agree (P := (W.withMap g).toMappedGraph)
        (Q := (W'.withMap g').toMappedGraph) F h h') φ (r' := (W'.freeEnds i).1)
          (arc_freeEnds F Φ h₀ h₁ h h' r r' i)
          ((pulledForm F Φ h₀ h₁ h' (g := g) r').colouring.track (W'.freeEnds i).1)
          ((W.form h r).colouring.track (W.freeEnds i).1) =
      between φ (markTrack i) ((W.form h r).tileClass i)
        ((W.form h r).colouring.track ((W.form h r).arcAt i)) :=
  (congrArg (· * _) (UprightCobordism.between_follow (fixesPoints_pull F h' (g := g) r')
    (pulled_inl F Φ h₀ h₁ h' r') (pulled_inr F Φ h₀ h₁ h' r') i _).symm).trans
      (UprightCobordism.between_mul_arcElem (P := (W.form h r).toUprightCobordism)
        (P' := (pulledForm F Φ h₀ h₁ h' (g := g) r').toUprightCobordism) (F.toUpright h h')
        (apply_place F Φ h₀ h₁) _ i _ _)

include h₀ h₁ h h' r r' in
/-- The tracks of a marked point in both graphs have the same image. -/
theorem follows_tipTrack (i : Marks M N) :
    F.Follows φ (W'.tipTrack i).track (W.tipTrack i).track 1 :=
  FurtherTheorems.GraphHQFT.Refinement.follows_of_eq (P := (W.withMap g).toMappedGraph)
    (Q := (W'.withMap g').toMappedGraph) F h h' (arc_freeEnds F Φ h₀ h₁ h h' r r' i)
    ((congrArg (· * _) (quot_tipTrack h' r' i)).trans
      ((between_tileClass_mul F Φ h₀ h₁ h h' r r' i).trans
        ((quot_tipTrack h r i).symm.trans (one_mul _).symm)))

/-- The isomorphisms of the colours of a marked point in both graphs. -/
theorem markIso_eq (i : Marks M N) : W'.markIso i =
    Φ.iso _ _ 1 (follows_tipTrack F Φ h₀ h₁ h h' r r' i) ≪≫ S.action.unitIso.app _ ≪≫
      W.markIso i := by
  rcases i with a | a
  · exact h₀.2 _ _ _ _ _
  · exact h₁.2 _ _ _ _ _

/-- **A refinement of coloured cobordisms is one of upright graphs**, for the map of the graph. -/
def refinementForm : (pulledForm F Φ h₀ h₁ h' (g := g) r').Refinement (W.form h r) where
  toDiffeomorph := F.toDiffeomorph
  isPreserving := F.isPreserving
  place_eq := apply_place F Φ h₀ h₁
  refines := F.toUpright h h'
  agree := FurtherTheorems.GraphHQFT.Refinement.agree (P := (W.withMap g).toMappedGraph)
    (Q := (W'.withMap g').toMappedGraph) F h h'
  colouringIso := Φ.toUpright (P := (W.withMap g).toMappedGraph)
    (Q := (W'.withMap g').toMappedGraph) h h' r.frame r'.frame r.colour_mem r'.colour_mem
  compIso_colourIso i := S.action.compIso_eq_of_one
    (UprightCobordism.between_follow (fixesPoints_pull F h' (g := g) r')
      (pulled_inl F Φ h₀ h₁ h' r') (pulled_inr F Φ h₀ h₁ h' r') i _).symm
    (markIso_eq F Φ h₀ h₁ h h' r r' i)
    (Φ.compIso_arcIso (P := (W.withMap g).toMappedGraph) (Q := (W'.withMap g').toMappedGraph)
      r.frame.toFrame r'.frame.toFrame h h' _ (arc_freeEnds F Φ h₀ h₁ h h' r r' i) _ 1
        (follows_tipTrack F Φ h₀ h₁ h h' r r' i) _ _
          ((between_tileClass_mul F Φ h₀ h₁ h h' r r' i).trans (one_mul _).symm)) _ _

end FurtherTheorems.GraphHQFT.GraphCobordism

end
