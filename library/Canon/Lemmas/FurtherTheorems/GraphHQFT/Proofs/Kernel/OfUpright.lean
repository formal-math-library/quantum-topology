/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Marks

/-!
# Graphs with cut arcs that refine an upright graph

A refinement of a coloured upright graph between coloured surfaces by a graph with cut arcs is a
coloured graph with cut arcs between these surfaces, for all tracks of its strands and coupons that
begin on the boundary with the tracks of the marked points.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism.Cutting`: refinements by graphs with cut arcs.
* `FurtherTheorems.GraphHQFT.UprightBordism.Cutting`: tracks and colours of such a refinement.
* `FurtherTheorems.GraphHQFT.UprightBordism.Cutting.bordism`: the coloured graph with cut arcs.
* `FurtherTheorems.GraphHQFT.UprightBordism.Cutting.refinement`: it refines the upright graph.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

namespace UprightGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : UprightGraph W)

/-- A point of a thickened arc is on the boundary only at an end that is not attached. -/
theorem arc_mem_boundary_iff (r : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.arc r p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ ∃ e, r ∉ range (Γ.leg !e) ∧ p.2.1 = level e := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
  exact (H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1

theorem coupon_notMem_boundary (c : Γ.Coupon) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.coupon c p ∉ (𝓡∂ (2 + 1)).boundary W.W := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
  intro h
  obtain ⟨e, he, -⟩ := (H p ⟨hU hp, fun h => h.elim, fun h => h.elim⟩).2.1.1 h
  exact he

theorem arc_level_mem_boundary_iff (r : Γ.Arc) (e : Bool) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    Γ.arc r (q.1, level e, q.2) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ r ∉ range (Γ.leg !e) := by
  rw [Γ.arc_mem_boundary_iff r ⟨hq.1, level_mem e, hq.2⟩]
  refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
  rintro ⟨e', h, he⟩
  obtain rfl : e = e' := by cases e <;> cases e' <;> simp [level] at he ⊢
  exact h

/-- Arcs with a common point of their ends are equal, and so are the ends. -/
theorem eq_of_arc_eq {r r' : Γ.Arc} {e e' : Bool} {q : ℝ × ℝ} (hq : q ∈ unitTile)
    (h : Γ.arc r (q.1, level e, q.2) = Γ.arc r' (q.1, level e', q.2)) : r = r' ∧ e = e' := by
  have hp : ∀ e, (q.1, level e, q.2) ∈ box := fun e => ⟨hq.1, level_mem e, hq.2⟩
  obtain rfl : r = r' := by_contra fun hr => (Γ.arc_disjoint r r' hr).ne_of_mem
    (mem_image_of_mem _ (hp e)) (mem_image_of_mem _ (hp e')) h
  have he : level e = level e' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    ((Γ.isThick_arc r).injOn_box (hp e) (hp e') h)
  exact ⟨rfl, by cases e <;> cases e' <;> simp [level] at he ⊢⟩

end UprightGraph

/-- Classes of paths with the same end are cancelled. -/
theorem trans_right_cancel {X : Type*} [TopologicalSpace X] {x y z : X}
    {α β : Path.Homotopic.Quotient x y} {γ : Path.Homotopic.Quotient y z}
    (h : α.trans γ = β.trans γ) : α = β := by
  have := congrArg (Path.Homotopic.Quotient.trans · γ.symm) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using this

theorem _root_.TensorCat.GroupAction.compIso_symm_trans {G : Type w} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (T : GroupAction G C) {a b c : G} {X Y Z : C}
    (hb : b = c) (h₁ : 1 = a) (h : a * b = c) (κ : Y ≅ (T.F b).obj Z) (e : X ≅ (T.F c).obj Z) :
    T.compIso h (Iso.refl _ ≪≫ (κ ≪≫ (T.congrIso hb).app Z ≪≫ e.symm).symm ≪≫
      (T.unitIso.app Y).symm ≪≫ (T.congrIso h₁).app Y) κ = e := by
  subst h₁ hb
  have h' : T.unitIso.inv.app Y ≫ (T.F 1).map κ.hom ≫ (T.mulIso h).hom.app Z = κ.hom :=
    congrArg Iso.hom (T.unitIso_compIso h κ)
  ext
  simp [GroupAction.compIso, FurtherTheory.GraphHQFT.transIso, GroupAction.congrIso, h']

theorem mid_mem_unitTile : ((1 / 2 : ℝ), (0 : ℝ)) ∈ unitTile :=
  ⟨by norm_num, by norm_num⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

namespace UprightCobordism

variable (P : UprightCobordism M N)

/-- A marked point is given by its arc and the end of this arc. -/
theorem mark_eq {i j : Marks M N} (h : P.arcAt i = P.arcAt j) (he : markEnd i = markEnd j) :
    i = j :=
  eq_of_markTile_eq mid_mem_unitTile mid_mem_unitTile (P.injective_place
    ((P.tile_eq i _ mid_mem_unitTile).trans
      ((by rw [h, he] : _ = _).trans (P.tile_eq j _ mid_mem_unitTile).symm)))

/-- **A graph with cut arcs that refines an upright graph** between marked surfaces, up to an
orientation preserving diffeomorphism, and ends on the boundary in the same way. -/
structure Cutting where
  /-- The manifold. -/
  space : HQFT.Cobordism.{0} 2
  /-- The diffeomorphism of the manifolds. -/
  toDiffeomorph : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ space.W
  isPreserving : P.space.orientation.IsPreserving space.orientation toDiffeomorph
  /-- The graph with cut arcs. -/
  graph : CutGraph space
  /-- It refines the upright graph. -/
  refines : graph.toUpright.Refinement P.graph toDiffeomorph
  thick_eq : ∀ r : graph.Strand, r.1.1 ∈ graph.cut → ∀ q ∈ unitTile,
    graph.thick r (q.1, level r.1.2, q.2) =
      toDiffeomorph (P.graph.arc (refines.arc r) (q.1, level r.1.2, q.2))

namespace Cutting

variable {P} (D : P.Cutting)

/-- The map off the refinement. -/
def map : C(↥D.graph.supportᶜ, X) :=
  P.map.comp ⟨fun w => ⟨D.toDiffeomorph.symm w, fun hw => w.2 (D.graph.support_toUpright.subset
    (D.toDiffeomorph.apply_symm_apply w ▸ D.refines.mapsTo_support hw))⟩,
      (D.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem map_eq {w : P.space.W} (h : D.toDiffeomorph w ∈ D.graph.supportᶜ)
    (h' : w ∈ P.graph.supportᶜ) : D.map ⟨D.toDiffeomorph w, h⟩ = P.map ⟨w, h'⟩ :=
  congrArg P.map (Subtype.ext (D.toDiffeomorph.symm_apply_apply w))

theorem agree :
    UprightGraph.Refinement.Agree D.toDiffeomorph (D.graph.uprightMap D.map) P.map := by
  intro w' w h
  obtain ⟨h', e⟩ := CutGraph.exists_uprightMap_eq (g := D.map) w' h
  exact e.trans (D.map_eq h' w.2)

theorem notMem_support {w : P.space.W} (h : D.toDiffeomorph w ∈ D.graph.supportᶜ) :
    w ∈ P.graph.supportᶜ := fun hw =>
  h (D.graph.support_toUpright.subset (D.refines.mapsTo_support hw))

theorem exists_mark (r : D.graph.Strand) (h : r.1.1 ∈ D.graph.cut) :
    ∃ i, P.arcAt i = D.refines.arc r ∧ markEnd i = r.1.2 := by
  refine P.exists_arcAt _ _ ((P.graph.arc_level_mem_boundary_iff _ _ mid_mem_unitTile).1 ?_)
  rw [← D.toDiffeomorph.preimage_boundary (by simp), mem_preimage,
    ← D.thick_eq r h _ mid_mem_unitTile]
  exact (D.graph.toUpright.arc_level_mem_boundary_iff r _ mid_mem_unitTile).2 fun hr =>
    D.graph.exists_legStrand_iff.1 hr h rfl

/-- The strand at an end of a cut arc. -/
def strand (i : ↥D.graph.cut × Bool) : D.graph.Strand :=
  ⟨(i.1, i.2), fun _ => i.1.2⟩

theorem bijective_mark :
    Bijective fun i : ↥D.graph.cut × Bool => (D.exists_mark (D.strand i) i.1.2).choose := by
  have H := fun i : ↥D.graph.cut × Bool => (D.exists_mark (D.strand i) i.1.2).choose_spec
  constructor
  · rintro ⟨a, e⟩ ⟨b, e'⟩ h
    obtain rfl : e = e' := (H (a, e)).2.symm.trans ((congrArg markEnd h).trans (H (b, e')).2)
    have hr := (H (a, e)).1.symm.trans ((congrArg P.arcAt h).trans (H (b, e)).1)
    have h₁ := D.thick_eq (D.strand (a, e)) a.2 _ mid_mem_unitTile
    have h₂ := D.thick_eq (D.strand (b, e)) b.2 _ mid_mem_unitTile
    rw [hr] at h₁
    have := (D.graph.toUpright.eq_of_arc_eq (r := D.strand (a, e)) (r' := D.strand (b, e))
      (e := e) (e' := e) mid_mem_unitTile (h₁.trans h₂.symm)).1
    exact congrArg (·, e) (Subtype.ext (congrArg (fun r : D.graph.Strand => r.1.1) this))
  · intro i
    have hb : P.graph.arc (P.arcAt i) (1 / 2, level (markEnd i), 0) ∈
        (𝓡∂ (2 + 1)).boundary P.space.W :=
      P.tile_eq i _ mid_mem_unitTile ▸ P.range_place ▸ mem_range_self _
    have hs : P.graph.arc (P.arcAt i) (1 / 2, level (markEnd i), 0) ∈ P.graph.support :=
      .inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ ⟨rfl, level_mem _, rfl⟩⟩)
    have hb := D.refines.mapsTo_boundary hb
    rcases D.refines.mapsTo_support hs with h | h <;> simp only [mem_iUnion, mem_image] at h
    · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := h
      exact (D.graph.toUpright.coupon_notMem_boundary c ⟨hs, ht, by norm_num⟩ (h ▸ hb)).elim
    · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := h
      obtain ⟨e, he, rfl : t = level e⟩ := (D.graph.toUpright.arc_mem_boundary_iff r
        ⟨by norm_num, ht, by norm_num⟩).1 (h ▸ hb)
      obtain ⟨hr, he⟩ := Classical.not_imp.1 (mt D.graph.exists_legStrand_iff.2 he)
      obtain rfl : r.1.2 = e := not_not.1 he
      have h' := P.graph.eq_of_arc_eq mid_mem_unitTile
        (D.toDiffeomorph.injective ((D.thick_eq r hr _ mid_mem_unitTile).symm.trans h))
      have H := H (⟨r.1.1, hr⟩, r.1.2)
      exact ⟨_, P.mark_eq (H.1.trans h'.1) (H.2.trans h'.2)⟩

/-- The marked point at an end of a cut arc. -/
def mark : ↥D.graph.cut × Bool ≃ Marks M N :=
  .ofBijective _ D.bijective_mark

theorem arcAt_mark (i : ↥D.graph.cut × Bool) : P.arcAt (D.mark i) = D.refines.arc (D.strand i) :=
  (D.exists_mark (D.strand i) i.1.2).choose_spec.1

theorem markEnd_mark (i : ↥D.graph.cut × Bool) : markEnd (D.mark i) = i.2 :=
  (D.exists_mark (D.strand i) i.1.2).choose_spec.2

theorem height_eq (r : D.graph.Strand) (h : r.1.1 ∈ D.graph.cut) :
    D.refines.height r (unitLevel r.1.2) = unitLevel r.1.2 :=
  D.refines.eq_height (D.thick_eq r h (1 / 2, 1) ⟨by norm_num, by norm_num⟩)

theorem map_front (i : ↥D.graph.cut × Bool) : D.graph.uprightMap D.map
    (D.graph.toUpright.front (D.strand i) (unitLevel i.2)) = markPoint (D.mark i) := by
  rw [← P.map_front, D.arcAt_mark, D.markEnd_mark]
  exact D.agree _ _ (D.thick_eq (D.strand i) i.1.2 (1 / 2, 1) ⟨by norm_num, by norm_num⟩)

/-- The class of paths along the parallel copy of a strand from its end on the boundary. -/
theorem along_trans_arcClass (i : ↥D.graph.cut × Bool) :
    (along ((D.graph.uprightMap D.map).comp (D.graph.toUpright.front (D.strand i)))
      (s := unitLevel i.2) (t := 1) (D.map_front i) rfl).trans
        (D.refines.arcClass D.agree (D.arcAt_mark i).symm) = P.tileClass (D.mark i) := by
  have h := along_comp (κ := P.map.comp (P.graph.front (P.arcAt (D.mark i))))
    (κ' := (D.graph.uprightMap D.map).comp (D.graph.toUpright.front (D.strand i)))
    (D.refines.height _) (fun t => (D.refines.map_front_eq D.agree (D.arcAt_mark i).symm t).symm)
    (s := unitLevel i.2) (t := 1) (D.map_front i) rfl
  refine (congrArg (Path.Homotopic.Quotient.trans · _) h).trans ((along_trans _ _ _).trans ?_)
  exact along_congr ((D.height_eq (D.strand i) i.1.2).trans
    (congrArg unitLevel (D.markEnd_mark i).symm)) rfl _ _

end Cutting

end UprightCobordism

namespace UprightBordism

variable (P : UprightBordism M N)

/-- **Tracks and colours of a refinement of a coloured upright graph** by a graph with cut arcs.  A
cut strand has the track that its marked point prescribes. -/
structure Cutting extends UprightCobordism.Cutting P.toUprightCobordism where
  /-- The track of a strand. -/
  track : ∀ r, Path x (toCutting.map (graph.strandBase r))
  /-- The track of a coupon. -/
  couponTrack : ∀ c, Path x (toCutting.map (graph.couponBase c))
  track_eq : ∀ r i (hr : refines.arc r = P.arcAt i), r.1.1 ∈ graph.cut → markEnd i = r.1.2 →
    Path.Homotopic.Quotient.trans (.mk (track r)) (refines.arcClass toCutting.agree hr) =
      (markTrack i).trans (P.tileClass i)
  /-- The colour of a strand. -/
  colour : graph.Strand → B
  /-- It is isomorphic to the colour of the arc on which the strand runs. -/
  iso : ∀ r, colour r ≅ (S.action.F (refines.arcElem toCutting.agree φ rfl (.mk (track r))
    (P.colouring.track (refines.arc r)))).obj (P.colouring.colour (refines.arc r))

namespace Cutting

variable {P} (D : P.Cutting)

/-- The colouring of the refinement. -/
def colouring : D.graph.toUpright.Colouring φ (D.graph.uprightMap D.map) S :=
  D.refines.colouring D.agree P.colouring (fun r => .mk (D.track r))
    (fun c => .mk (D.couponTrack c)) D.iso

theorem between_eq (i : ↥D.graph.cut × Bool) :
    D.refines.arcElem D.agree φ (D.arcAt_mark i).symm (.mk (D.track (D.strand i)))
      (P.colouring.track (P.arcAt (D.mark i))) =
    between φ (markTrack (D.mark i)) (P.tileClass (D.mark i))
      (P.colouring.track (P.arcAt (D.mark i))) :=
  congrArg (FurtherTheory.GraphHQFT.quot φ · _)
    (D.track_eq _ _ (D.arcAt_mark i).symm i.1.2 (D.markEnd_mark i))

/-- **The coloured graph with cut arcs between the surfaces.** -/
def bordism : CutBordism M N where
  space := D.space
  graph := D.graph
  map := D.map
  colouring := .ofTracks D.track D.couponTrack D.colouring.colour_mem D.colouring.hom
  place := (⟨D.toDiffeomorph, D.toDiffeomorph.continuous⟩ : C(P.space.W, D.space.W)).comp P.place
  injective_place := D.toDiffeomorph.injective.comp P.injective_place
  range_place := (range_comp D.toDiffeomorph P.place).trans (by
    rw [P.range_place]; exact D.toDiffeomorph.image_boundary (by simp))
  mark := D.mark
  mark_end := D.markEnd_mark
  tile_eq i q hq := by
    refine (congrArg D.toDiffeomorph (P.tile_eq _ q hq)).trans ?_
    rw [D.arcAt_mark, D.markEnd_mark]
    exact (D.thick_eq (D.strand i) i.1.2 q hq).symm
  map_inl m h := (D.map_eq h (D.notMem_support h)).trans (P.map_inl m _)
  map_inr m h := (D.map_eq h (D.notMem_support h)).trans (P.map_inr m _)
  colourIso r h := D.refines.arcIso D.agree D.iso (D.arcAt_mark (⟨r.1.1, h⟩, r.1.2)).symm ≪≫
    (S.action.congrIso (D.between_eq (⟨r.1.1, h⟩, r.1.2))).app _ ≪≫ (P.colourIso _).symm
  track_eq r h := by
    let i : ↥D.graph.cut × Bool := (⟨r.1.1, h⟩, r.1.2)
    let p : Path (markPoint (D.mark i)) (D.map (D.graph.strandBase r)) :=
      ((straight (unitLevel r.1.2) 1).map
        ((D.graph.uprightMap D.map).comp (D.graph.toUpright.front r)).continuous).cast
          (D.map_front i).symm rfl
    refine ⟨p, fun u => CutGraph.exists_uprightMap_eq (g := D.map) _
      (CutGraph.front_straight r _ _ u ?_), ?_⟩
    · change level _ + u * (1 - level _) = _
      ring
    · have h₁ := mk_eq_along (κ := (D.graph.uprightMap D.map).comp (D.graph.toUpright.front r))
        (D.map_front i) rfl p (straight (unitLevel r.1.2) 1) fun _ => rfl
      have h₂ := D.track_eq r _ (D.arcAt_mark i).symm h (D.markEnd_mark i)
      rw [← D.along_trans_arcClass i, ← Path.Homotopic.Quotient.trans_assoc] at h₂
      exact (congrArg _ h₁).trans (trans_right_cancel h₂).symm

theorem compIso_colourIso (i : Marks M N) : S.action.compIso
    (UprightCobordism.between_mul_arcElem (P' := D.bordism.uprightCobordism) D.refines
      (fun _ => rfl) D.agree i _ _) (D.bordism.upright.colourIso i)
        (D.refines.arcIso D.agree D.iso (UprightCobordism.arc_arcAt
          (P' := D.bordism.uprightCobordism) D.refines (fun _ => rfl) i)) = P.colourIso i := by
  have key : ∀ j (hj : j = i) (hr : D.refines.arc (D.bordism.strandAt i) = P.arcAt j)
      (hr' : D.refines.arc (D.bordism.strandAt i) = P.arcAt i) (hb : D.refines.arcElem D.agree φ hr
        (.mk (D.track _)) (P.colouring.track _) = between φ (markTrack j) (P.tileClass j) _) {a : G}
      (h₁ : 1 = a) (h : a * D.refines.arcElem D.agree φ hr' (.mk (D.track _))
        (P.colouring.track _) = between φ (markTrack i) (P.tileClass i) (P.colouring.track _)),
      S.action.compIso h (eqToIso (congrArg markColour hj.symm) ≪≫
        (D.refines.arcIso D.agree D.iso hr ≪≫ (S.action.congrIso hb).app _ ≪≫
          (P.colourIso j).symm).symm ≪≫ (S.action.unitIso.app _).symm ≪≫
            (S.action.congrIso h₁).app _) (D.refines.arcIso D.agree D.iso hr') = P.colourIso i := by
    rintro _ rfl hr _ hb a h₁ h
    exact S.action.compIso_symm_trans _ _ _ _ _
  exact key _ (D.bordism.mark_strandAt i) _ _ _ _ _

/-- **It refines the upright graph.** -/
def refinement : D.bordism.upright.Refinement P where
  toDiffeomorph := D.toDiffeomorph
  isPreserving := D.isPreserving
  place_eq _ := rfl
  refines := D.refines
  agree := D.agree
  colouringIso :=
    { iso := D.iso
      hom_comp c := by
        have h := (D.refines.colouringIso D.agree P.colouring (fun r => .mk (D.track r))
          (fun c => .mk (D.couponTrack c)) D.iso).hom_comp c
        have e := CutGraph.Colouring.hom_toUpright_ofTracks D.track D.couponTrack
          D.colouring.colour_mem D.colouring.hom (D.refines.coupon c)
        exact (congrArg (fun f => f ≫ (D.refines.baseIso D.agree D.iso c true).hom) e).trans h
      hom_inserted c hc := by
        have h := (D.refines.colouringIso D.agree P.colouring (fun r => .mk (D.track r))
          (fun c => .mk (D.couponTrack c)) D.iso).hom_inserted c hc
        exact (CutGraph.Colouring.hom_toUpright_ofTracks _ _ _ _ _).trans h }
  compIso_colourIso := D.compIso_colourIso

end Cutting

end UprightBordism

end FurtherTheorems.GraphHQFT

end
