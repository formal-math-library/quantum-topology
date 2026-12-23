/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Ends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Glued
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.CutExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Moved
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Gluing

/-!
# Cylinders are absorbed

A coloured graph between coloured surfaces, with coupons near one of the surfaces, is glued from the
cylinder over this surface and the graph without these coupons.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.collapsed`: the graph with its map after the collapse of a
  collar.
* `FurtherTheorems.GraphHQFT.CutBordism.gluingIn`, `FurtherTheorems.GraphHQFT.CutBordism.gluingOut`: the
  graph with coupons near the incoming or the outgoing surface is glued.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB Manifold
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

theorem TiledSurface.isTied_postBeads (L : TiledSurface X x) (o : Bool) :
    (L.postBeads o).graph.IsTied :=
  (L.postBeads o).isTied fun r => .inr ⟨L.sign r == o, (L.tips_postBeads o).superset rfl⟩

theorem CutGraph.MarkedEnd.isTied_beads {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}
    {L : TiledSurface X x} {o : Bool} (E : Γ.MarkedEnd L o) (c : Γ.Collar E.incl) :
    (E.beads c).graph.IsTied :=
  (E.beads c).isTied fun r => .inl (Γ.isTied_toUpright r)

namespace CutBordism

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  (P : CutBordism M N)

section Collapsed

variable {L : TiledSurface X x} {o : Bool} (E : P.graph.MarkedEnd L o) (c : P.graph.Collar E.incl)

theorem collapse_place (τ : I) (m : M.M ⊕ N.M) : E.collapse c (τ, P.place m) = P.place m :=
  E.collapse_of_mem_boundary c τ (P.range_place ▸ mem_range_self m)

/-- The graph with its map after the collapse of a collar. -/
def collapsed : CutBordism M N :=
  P.moved (E.collapseHomotopy c P.map)
    ⟨fun p hp h t => (congrArg P.map (Subtype.ext (P.collapse_place E c t _))).trans
        ((P.map_inl ⟨p, fun a e => M.mark_notMem a (e ▸ hp)⟩ h).trans (M.charMap.2 _ hp)),
      fun p hp h t => (congrArg P.map (Subtype.ext (P.collapse_place E c t _))).trans
        ((P.map_inr ⟨p, fun a e => N.mark_notMem a (e ▸ hp)⟩ h).trans (N.charMap.2 _ hp))⟩
    (fun m h => (congrArg P.map (Subtype.ext (P.collapse_place E c 1 _))).trans (P.map_inl m h))
    fun m h => (congrArg P.map (Subtype.ext (P.collapse_place E c 1 _))).trans (P.map_inr m h)

end Collapsed

variable {P} {L : LabelledSurface S φ} {o : Bool} (E : P.graph.MarkedEnd L.toTiledSurface o)
  (c : P.graph.Collar E.incl)

/-- **The colours of the marked points of an end** are those of the strands there, up to the
elements by which the chosen tracks, led along the strands, differ from those of the strands. -/
structure MarkIso where
  map_eq : ∀ (m : L.Off) h, P.map ⟨E.incl m, h⟩ = L.charMap.1 m
  /-- The classes of paths along the strands. -/
  line (a) : Path.Homotopic.Quotient (L.charMap.1 (L.pushed a))
    ((P.collapsed E c).upright.map ((P.collapsed E c).upright.graph.front (E.strand a) 1))
  line_eq : ∀ a, ∃ h, line a = along ((P.collapsed E c).upright.map.comp
    ((P.collapsed E c).upright.graph.front (E.strand a))) (s := unitLevel (L.sign a == o)) (t := 1)
      h rfl
  /-- The isomorphisms. -/
  iso (a) : L.colour a ≅ (S.action.F (between φ (TiledSurface.image (L.track a).2) (line a)
    ((P.collapsed E c).upright.colouring.track (E.strand a)))).obj
      ((P.collapsed E c).upright.colouring.colour (E.strand a))

/-- The colours of the marked points of the incoming surface. -/
def inIso (h : IsEnd P.space M.toPointedClosedManifold false fun m => P.place (.inl m))
    (c : P.graph.Collar (P.inEnd h).incl) : MarkIso (P.inEnd h) c where
  map_eq := P.map_inl
  line a := (P.collapsed (P.inEnd h) c).uprightCobordism.tileClass (.inl a)
  line_eq a := ⟨_, along_congr (congrArg unitLevel (beq_false (M.sign a)).symm) rfl _ _⟩
  iso a := (P.collapsed (P.inEnd h) c).upright.colourIso (.inl a)

/-- The colours of the marked points of the outgoing surface. -/
def outIso (h : IsEnd P.space N.toPointedClosedManifold true fun m => P.place (.inr m))
    (c : P.graph.Collar (P.outEnd h).incl) : MarkIso (P.outEnd h) c where
  map_eq := P.map_inr
  line a := (P.collapsed (P.outEnd h) c).uprightCobordism.tileClass (.inr a)
  line_eq a := ⟨_, along_congr (congrArg unitLevel (beq_true (N.sign a)).symm) rfl _ _⟩
  iso a := (P.collapsed (P.outEnd h) c).upright.colourIso (.inr a)

variable [PathConnectedSpace X]

variable (L o) in
/-- The cylinder with coupons. -/
abbrev postCylinder : UprightBordism L L :=
  L.uprightCylinder.withBeads (L.postBeads o)

/-- The graph with coupons near a surface. -/
abbrev ringed : UprightBordism M N :=
  (P.collapsed E c).upright.withBeads (E.beads c)

/-- The colours of the pushed graph. -/
def pushIso : (E.pushEmbedding c).ColouringIso (E.agree_push c P.map) (ringed E c).colouring
    (P.collapsed E c).upright.colouring :=
  .ofRefinement (E.agree_push c P.map)
    ((P.collapsed E c).upright.withBeadsRefinement (E.beads c)).colouringIso
    CutGraph.MarkedEnd.arcClass_push rfl

variable {E c}

theorem pushIso_eq {r : P.graph.Strand} {r' : (E.beads c).Piece}
    (hr : (E.pushEmbedding c).arc r = r') (hb : (E.beads c).base r' = r) {Y : B} {b d : G}
    {y : Y ≅ (S.action.F b).obj ((ringed E c).colouring.colour r')}
    {κ : Y ≅ (S.action.F d).obj ((P.collapsed E c).upright.colouring.colour r)} {hy}
    (hy' : S.action.compIso hy y ((E.beads c).refinement.arcIso ((E.beads c).agree_map _)
      ((P.collapsed E c).upright.withBeadsRefinement (E.beads c)).colouringIso.iso hb) = κ) (h) :
    S.action.compIso h y ((E.pushEmbedding c).arcIso (E.agree_push c P.map) (pushIso E c).iso hr) =
      κ := by
  have e := UprightGraph.Embedding.arcElem_eq (φ := φ) (E.agree_push c P.map)
    (R := (E.beads c).refinement) (CutGraph.MarkedEnd.arcClass_push (E := E)) hr hb
    ((ringed E c).colouring.track r') ((P.collapsed E c).upright.colouring.track r)
  refine (congrArg (S.action.compIso h y) (UprightGraph.Embedding.arcIso_ofRefinementIso
    (E.agree_push c P.map) _ CutGraph.MarkedEnd.arcClass_push hr hb (by rw [e]))).trans ?_
  exact (S.action.compIso_trans_eqToIso e.symm _ _ _ _).trans hy'

variable (T : MarkIso E c)

/-- The colours of the cylinder. -/
def cylinderIso : (E.cylinderEmbedding c).ColouringIso (E.agree_cylinder c P.map T.map_eq)
    (ringed E c).colouring (postCylinder L o).colouring :=
  .ofInserted (E.agree_cylinder c P.map T.map_eq)
    (L.uprightCylinder.withBeadsRefinement (L.postBeads o)).colouringIso
    ((P.collapsed E c).upright.withBeadsRefinement (E.beads c)).colouringIso
    (fun r => (E.stubs c).base_piece _ r) T.iso
    (E.arcElem_mul c P.map T.map_eq T.line_eq _ _ _) (fun _ ⟨a, _⟩ => a.elim0)
    (Sum.rec (fun d => d.elim0) fun _ ⟨_, h⟩ => Sum.inl_ne_inr h)

section Marks

variable {r : (L.postBeads o).Piece} {r' : (E.beads c).Piece}
  (hr : (E.cylinderEmbedding c).arc r = r') {a : Fin L.marks} (ha : (L.postBeads o).base r = a)
  {d m : G} {κ : L.colour a ≅ (S.action.F d).obj ((postCylinder L o).colouring.colour r)}
  {hκ : d * (L.postBeads o).refinement.arcElem ((L.postBeads o).agree_map _) φ ha
    ((postCylinder L o).colouring.track r) (L.uprightCylinder.colouring.track a) = m} (hm : 1 = m)
  (hκ' : S.action.compIso hκ κ ((L.postBeads o).refinement.arcIso ((L.postBeads o).agree_map _)
      (L.uprightCylinder.withBeadsRefinement (L.postBeads o)).colouringIso.iso ha) =
    (S.action.unitIso.app (L.colour a)).symm ≪≫ (S.action.congrIso hm).app (L.colour a))

include hm hκ'

theorem cylinderIso_eq (hb : (E.beads c).base r' = E.strand a) {b : G}
    {y : L.colour a ≅ (S.action.F b).obj ((ringed E c).colouring.colour r')} {hy}
    (hy' : S.action.compIso hy y ((E.beads c).refinement.arcIso ((E.beads c).agree_map _)
      ((P.collapsed E c).upright.withBeadsRefinement (E.beads c)).colouringIso.iso hb) = T.iso a)
    (h) : S.action.compIso h y ((E.cylinderEmbedding c).arcIso (E.agree_cylinder c P.map T.map_eq)
      (cylinderIso T).iso hr) = κ :=
  S.action.compIso_eq_of_compIso hm (UprightGraph.Embedding.compIso_arcIso
    (E.agree_cylinder c P.map T.map_eq)
    (L.uprightCylinder.withBeadsRefinement (L.postBeads o)).colouringIso
    ((P.collapsed E c).upright.withBeadsRefinement (E.beads c)).colouringIso
    (fun r => (E.stubs c).base_piece _ r) T.iso
    (E.arcElem_mul c P.map T.map_eq T.line_eq _ _ _) hr ha hb) hy' hκ' h

/-- **Where the cylinder and the pushed graph meet**, the colours are isomorphic to those of the
marked points. -/
theorem exists_seam (hr' : (E.pushEmbedding c).arc (E.strand a) = r') (b : G) (h₀ h₁) :
    ∃ f : L.colour a ≅ (S.action.F b).obj ((ringed E c).colouring.colour r'),
      S.action.compIso h₀ f ((E.cylinderEmbedding c).arcIso (E.agree_cylinder c P.map T.map_eq)
        (cylinderIso T).iso hr) = κ ∧
      S.action.compIso h₁ f ((E.pushEmbedding c).arcIso (E.agree_push c P.map)
        (pushIso E c).iso hr') = T.iso a := by
  subst hr'
  have e := UprightGraph.Embedding.arcElem_eq (φ := φ) (E.agree_push c P.map)
    (R := (E.beads c).refinement) (CutGraph.MarkedEnd.arcClass_push (E := E)) (r := E.strand a) rfl
    rfl ((ringed E c).colouring.track _) ((P.collapsed E c).upright.colouring.track _)
  have h := S.action.compIso_rightDivIso (e ▸ h₁) (T.iso a) ((E.beads c).refinement.arcIso
    ((E.beads c).agree_map _)
    ((P.collapsed E c).upright.withBeadsRefinement (E.beads c)).colouringIso.iso
    (r' := (E.pushEmbedding c).arc (E.strand a)) rfl)
  exact ⟨_, cylinderIso_eq T hr ha hm hκ' rfl h h₀, pushIso_eq rfl rfl h h₁⟩

end Marks

/-- **The graph with coupons near the incoming surface is glued from a cylinder and the graph.** -/
def gluingIn (h : IsEnd P.space M.toPointedClosedManifold false fun m => P.place (.inl m))
    (c : P.graph.Collar (P.inEnd h).incl) : UprightBordism.Gluing (postCylinder M false)
      (P.collapsed (P.inEnd h) c).upright (ringed (P.inEnd h) c) where
  left := (P.inEnd h).cylinderEmbedding c
  right := (P.inEnd h).pushEmbedding c
  isGlued := (P.inEnd h).isGlued c
  left_inl m := (P.inEnd h).cylinderMap_level c m
  right_inr _ := (P.inEnd h).push_of_mem_boundary c (P.range_place ▸ mem_range_self _)
    fun ⟨_, e⟩ => Sum.inl_ne_inr (P.injective_place e)
  left_inr m := (P.inEnd h).cylinderMap_level_not c m
  map_left := (P.inEnd h).agree_cylinder c P.map P.map_inl
  map_right := (P.inEnd h).agree_push c P.map
  isoLeft := cylinderIso (inIso h c)
  isoRight := pushIso (P.inEnd h) c
  colour_inl a hr h' := cylinderIso_eq (inIso h c) hr ((M.postBeads false).base_tip _ _)
    (M.between_tileClass (.inl a)).symm
    ((M.uprightCylinder.withBeadsRefinement _).compIso_colourIso (.inl a))
    (((P.inEnd h).beads c).base_tip _ _)
    (((P.collapsed (P.inEnd h) c).upright.withBeadsRefinement _).compIso_colourIso (.inl a)) h'
  colour_inr a hr h' := pushIso_eq hr (((P.inEnd h).beads c).base_tip _ _)
    (((P.collapsed (P.inEnd h) c).upright.withBeadsRefinement _).compIso_colourIso (.inr a)) h'
  colour_seam a hr b h₀ h₁ := exists_seam (inIso h c) rfl ((M.postBeads false).base_tip _ _)
    (M.between_tileClass (.inr a)).symm
    ((M.uprightCylinder.withBeadsRefinement _).compIso_colourIso (.inr a)) hr b h₀ h₁

/-- **The graph with coupons near the outgoing surface is glued from the graph and a cylinder.** -/
def gluingOut (h : IsEnd P.space N.toPointedClosedManifold true fun m => P.place (.inr m))
    (c : P.graph.Collar (P.outEnd h).incl) : UprightBordism.Gluing
      (P.collapsed (P.outEnd h) c).upright (postCylinder N true) (ringed (P.outEnd h) c) where
  left := (P.outEnd h).pushEmbedding c
  right := (P.outEnd h).cylinderEmbedding c
  isGlued := ((P.outEnd h).isGlued c).symm
  left_inl _ := (P.outEnd h).push_of_mem_boundary c (P.range_place ▸ mem_range_self _)
    fun ⟨_, e⟩ => Sum.inr_ne_inl (P.injective_place e)
  right_inr n := (P.outEnd h).cylinderMap_level c n
  left_inr n := ((P.outEnd h).cylinderMap_level_not c n).symm
  map_left := (P.outEnd h).agree_push c P.map
  map_right := (P.outEnd h).agree_cylinder c P.map P.map_inr
  isoLeft := pushIso (P.outEnd h) c
  isoRight := cylinderIso (outIso h c)
  colour_inl a hr h' := pushIso_eq hr (((P.outEnd h).beads c).base_tip _ _)
    (((P.collapsed (P.outEnd h) c).upright.withBeadsRefinement _).compIso_colourIso (.inl a)) h'
  colour_inr a hr h' := cylinderIso_eq (outIso h c) hr ((N.postBeads true).base_tip _ _)
    (N.between_tileClass (.inr a)).symm
    ((N.uprightCylinder.withBeadsRefinement _).compIso_colourIso (.inr a))
    (((P.outEnd h).beads c).base_tip _ _)
    (((P.collapsed (P.outEnd h) c).upright.withBeadsRefinement _).compIso_colourIso (.inr a)) h'
  colour_seam a hr b h₀ h₁ := by
    obtain ⟨f, hf, hf'⟩ := exists_seam (outIso h c) hr ((N.postBeads true).base_tip _ _)
      (N.between_tileClass (.inl a)).symm
      ((N.uprightCylinder.withBeadsRefinement _).compIso_colourIso (.inl a)) rfl b h₁ h₀
    exact ⟨f, hf', hf⟩

end CutBordism

end FurtherTheorems.GraphHQFT

end
