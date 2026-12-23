/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.End
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Thin

/-!
# Choices for the matrices of a composite

A composite and both parts have choices for their matrices whose maps are put together.  At the copy
of a stratum the path of the composite and that of the parts differ by an element of the group.  The
tracks of the stratum differ by the same element.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.withPath`: a choice with other paths.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice`: choices that go together.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.turn`: the elements at the copies.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.exists_choice`: there are such choices.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.differsBy_arc_left` and the theorems
  after it: the tracks of arcs, of coupons and of marked points.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The line in front of a free half of an arc, in the coordinates of its strip. -/
theorem copyPath_eq_block {h : Fin Γ.arcs × Bool} (hf : ¬ ∃ l : Γ.Leg, l.tip = h) (o : Bool)
    (u : I) :
    (Γ.copyPath (.inl h.1) (endPlace h.2) centre u : W.W) = block (h, o) (1 - u, 0, 1) := by
  rw [block_free hf]
  refine congrArg (Γ.arc h.1) (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    simp [AffineMap.lineMap_apply, endPlace, centre]
  ring

/-- The path from the middle of a coupon with one arc on a base to the middle of this arc, in the
coordinates of the strip. -/
theorem legPath_eq_block {c : Fin Γ.coupons} {top : Bool} (hl : (Γ.legs c top).length = 1)
    (l : Fin (Γ.legs c top).length) (o : Bool) (u : I) :
    (Γ.legPath c top l u : W.W) = block ((Γ.legs c top).get l, o) (1 - u, 0, 1) := by
  rw [legPath, Path.trans_apply]
  split_ifs with h
  · obtain ⟨q, rfl, e⟩ := block_zero_seat ⟨c, top, l⟩ o (s := 1 - u) (by linarith)
      (by linarith [u.2.1]) (ζ := 1) (by norm_num)
    refine Eq.trans ?_ e.symm
    refine congrArg (Γ.coupon c) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · have hi : (l : ℕ) = 0 := by omega
      simp [AffineMap.lineMap_apply, legPlace, centre, FieldTheoryResults.SurgeryHQFT.portPlace, hl, hi]
      norm_num
    · simp only [AffineMap.lineMap_apply, legPlace, centre, Prod.smul_snd, Prod.snd_add,
        vsub_eq_sub, vadd_eq_add, smul_eq_mul, Prod.snd_sub]
      ring
  · refine Eq.trans ?_ (block_zero_arm ⟨c, top, l⟩ o (s := 1 - u) (by linarith) 1).symm
    refine congrArg (Γ.arc _) (Prod.ext ?_ (Prod.ext ?_ rfl))
    · simp [AffineMap.lineMap_apply, endPlace, centre]
    · simp [AffineMap.lineMap_apply, endPlace, centre]
      ring

theorem front_mem (u : I) : ((1 - (u : ℝ), 1) : ℝ × ℝ) ∈ stripBox :=
  ⟨⟨by linarith [u.2.2], by linarith [u.2.1]⟩, by norm_num⟩

/-- How the coordinates of a strip run along its front. -/
theorem StripMap.exists_front (A : Γ.StripMap) (h : Fin Γ.arcs × Bool) : ∃ α : I → I,
    Continuous α ∧ α 0 = 0 ∧ α 1 = 1 ∧ ∀ u : I, A.map h (1 - u, 1) = (1 - (α u : ℝ), 1) := by
  have hs := (sides_of_corners (A.continuousOn h) (A.bijOn h) (A.map_corner h)).1 true
  refine ⟨fun u => ⟨1 - (A.map h (1 - u, 1)).1, ?_⟩, ?_, ?_, ?_, fun u => ?_⟩
  · have := ((A.bijOn h).mapsTo (front_mem u)).1
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · exact (continuous_const.sub (continuous_fst.comp ((A.continuousOn h).comp_continuous
      (by fun_prop) front_mem))).subtype_mk _
  · have h₁ : A.map h (1, 1) = (1, 1) := A.map_corner h true true
    exact Subtype.ext (by simp [h₁])
  · have h₀ : A.map h (0, 1) = (0, 1) := A.map_corner h false true
    exact Subtype.ext (by simp [h₀])
  · exact Prod.ext (by simp) (hs _ (front_mem u).1)

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

section

variable {φ : FundamentalGroup.Concat X x ≃* G} {M : ColouredSurface S φ} {b : Frame M}

/-- The middle of the front of a tile is in front of the end of the arc. -/
theorem ColouredSurface.EndIso.Fits.offMarks_front {R : ColouredXGraph S φ} {o : Bool}
    {f : M.EndIso R o} (hb : f.Fits b) (m : M.marks) : f.offMarks (b.front m) =
      R.graph.copyPoint (.inl (f.tip m).1) (RibbonGraph.endPlace (f.tip m).2) :=
  Subtype.ext ((hb m).self_of_nhdsSet (1 / 2, 1) ⟨by norm_num, by norm_num⟩)

/-- **The track of the arc at a marked point** runs along the way of the frame to the front of the
tile and on in front of the arc. -/
theorem ColouredSurface.EndIso.Fits.track_eq {R : ColouredXGraph S φ} {o : Bool}
    {f : M.EndIso R o} (hb : f.Fits b) (m : M.marks) :
    f.track (b.track m) = ((b.way m).map f.offMarks).trans (.mk ((R.graph.copyPath
      (.inl (f.tip m).1) (RibbonGraph.endPlace (f.tip m).2) RibbonGraph.centre).cast
        (hb.offMarks_front m) rfl)) := by
  obtain ⟨δ, δ', hδ, hδ', h₁, h₂⟩ := b.leads m
  rw [← hδ, ← hδ']
  have ht : f.IsAbove δ' ⟨1 / 2, by norm_num, by norm_num⟩ := by
    refine ⟨Subtype.mk_lt_mk.2 (by norm_num), fun s hs hs' => ?_⟩
    have hs : (1 / 2 : ℝ) ≤ s := hs
    have hs' : (s : ℝ) < 1 := hs'
    rw [h₂ s hs]
    have hq : ((1 / 2, 2 - 2 * s) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by linarith, by linarith⟩
    rw [(hb m).self_of_nhdsSet _ hq]
    exact ⟨(1 / 2, level (f.tip m).2, 2 - 2 * s), ⟨⟨by norm_num, RibbonGraph.level_mem _, hq.2⟩,
      by linarith⟩, rfl⟩
  have e : (⟨δ'.1 _, δ'.2.1 _ ht.1⟩ : ↥M.marksᶜ) = b.front m :=
    Subtype.ext ((h₂ _ le_rfl).trans (by norm_num [Tiles.front]))
  refine (f.track_eq δ' ht (ρ := (R.graph.copyPath (.inl (f.tip m).1)
    (RibbonGraph.endPlace (f.tip m).2) RibbonGraph.centre).cast
      ((congrArg f.offMarks e).trans (hb.offMarks_front m)) rfl) fun s => ?_).trans
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_)))
  · exact R.graph.copyPoint_mem_above _ _
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h
    · refine congrArg f.offMarks (Subtype.ext ?_)
      have hs : 2 * ((⟨1 / 2, by norm_num, by norm_num⟩ * ⟨2 * (s : ℝ), by linarith [s.2.1],
          by linarith⟩ : I) : ℝ) = 2 * s := by
        rw [Icc.coe_mul]
        ring
      refine (h₁ _ (by linarith)).trans (congrArg Subtype.val ?_)
      exact (congrArg δ.extend hs).trans (δ.extend_apply ⟨by linarith [s.2.1], by linarith⟩)
    · rfl

end

namespace ColouredCobordism

section

variable {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}

open scoped Classical in
/-- **A choice with other paths** away from the boundary and from the copies of the strata. -/
def Choice.withPath (d : P.Choice a b) (η : ∀ q, Path (d.map.1.1 q) x) : P.Choice a b :=
  { d with
    path := fun w => if (w : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∨
      w ∈ range P.graph.copy then d.path w else η w
    source := { d.source with
      path_eq := fun m w e t => by
        rw [if_pos (.inl (e ▸ P.source.mem_boundary _))]
        exact d.source.path_eq m w e t }
    target := { d.target with
      path_eq := fun m w e t => by
        rw [if_pos (.inl (e ▸ P.target.mem_boundary _))]
        exact d.target.path_eq m w e t }
    path_copy := fun e => by
      rw [if_pos (.inr (mem_range_self e))]
      exact d.path_copy e }

end

variable {T : PointedEilenbergMacLaneOne G X x}
  {L M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism L M}
  {P' : ColouredCobordism M N} {Q : ColouredCobordism L N}

namespace Composite

/-- **Choices for a composite and for both parts**, with maps that are put together. -/
structure Choice (D : P.Composite P' Q) (a : Frame L) (b : Frame M) (c : Frame N) where
  /-- The choice for the first part. -/
  left : P.Choice a b
  /-- The choice for the second part. -/
  right : P'.Choice b c
  /-- The choice for the composite. -/
  whole : Q.Choice a c
  /-- The map off both graphs. -/
  map : C(↥D.thinᶜ, X)
  map_left : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = D.j₀ w.1 →
    map w' = left.map.1.1 w
  map_right : ∀ (w : ↥P'.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = D.j₁ w.1 →
    map w' = right.map.1.1 w
  map_whole : ∀ (w : ↥Q.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = w.1 →
    whole.map.1.1 w = map w'
  /-- Images of tracks differ by the same elements as for the maps of the composite. -/
  differsBy_left {q : Q.Point} {p : P.Point} {w' w} (γ' : Path.Homotopic.Quotient q.1 w')
    (γ : Path.Homotopic.Quotient p.1 w) (g : G) (hw : (w' : Q.space.W) = D.j₀ w.1) :
    GGraph.DiffersBy T.fundamentalGroupEquiv whole.map left.map γ' γ g →
      GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₀.map γ' γ g
  differsBy_right {q : Q.Point} {p : P'.Point} {w' w} (γ' : Path.Homotopic.Quotient q.1 w')
    (γ : Path.Homotopic.Quotient p.1 w) (g : G) (hw : (w' : Q.space.W) = D.j₁ w.1) :
    GGraph.DiffersBy T.fundamentalGroupEquiv whole.map right.map γ' γ g →
      GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₁.map γ' γ g

/-- **There are choices that go together**, with given coordinates of the strips. -/
theorem exists_choice (D : P.Composite P' Q) (a : Frame L) (b : Frame M) (c : Frame N)
    {A : P.graph.StripMap} {A' : P'.graph.StripMap} {B : Q.graph.StripMap}
    (hA : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map (P.tip m) (1, ζ) = (1, ζ))
    (hA' : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A'.map (P'.tip m) (1, ζ) = (1, ζ))
    (hB : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, B.map (Q.tip m) (1, ζ) = (1, ζ)) :
    ∃ d : D.Choice a b c, d.left.strips = A ∧ d.right.strips = A' ∧ d.whole.strips = B ∧
      d.left.rises = (fun _ => true) ∧ d.right.rises = (fun _ => true) ∧
        d.whole.rises = fun _ => true := by
  have := T.isEilenbergMacLaneOne.1
  have hm : D.part₁.map.1.1.comp P'.source.offMarks = D.part₀.map.1.1.comp P.target.offMarks :=
    ContinuousMap.ext fun m => (D.map_eq _ _ (D.isSplit.apply_eq m)).symm
  obtain ⟨H⟩ := P.source.homotopicRel D.part₀.map a.map
  obtain ⟨K⟩ := P.target.homotopicRel D.part₀.map b.map
  obtain ⟨K'⟩ := P'.target.homotopicRel D.part₁.map c.map
  obtain ⟨g, L₀, h₀, h₁⟩ := P.exists_homotopyRel D.part₀.map H K
  obtain ⟨g', L₁, h₀', h₁'⟩ := P'.exists_homotopyRel D.part₁.map (K.cast hm.symm rfl) K'
  obtain ⟨f, e, J, hf, hf', he, hJ, hJ'⟩ := D.exists_map L₀ L₁ fun t w w' e => by
    obtain ⟨m, hw, hw'⟩ := D.isSplit.exists_eq _ _ e
    have hm : m ∈ M.marksᶜ := fun h => w.2 (hw ▸ (P.target.mem_marks m).2 h)
    obtain rfl : P.target.offMarks ⟨m, hm⟩ = w := Subtype.ext hw
    obtain rfl : P'.source.offMarks ⟨m, hm⟩ = w' := Subtype.ext hw'
    exact (h₁ t _).trans (h₀' t _).symm
  choose p t using fun e => P.toXGraph.exists_track e
  choose p' t' using fun e => P'.toXGraph.exists_track e
  choose q s using fun e => Q.toXGraph.exists_track e
  refine ⟨{
    left := { Choice.ofTracks
        (fun m => (L₀.apply_one _).symm.trans ((h₀ 1 m).trans (H.apply_one m)))
        (fun m => (L₀.apply_one _).symm.trans ((h₁ 1 m).trans (K.apply_one m)))
        fun e => (t e).some with
      strips := A
      strips_eq := hA }
    right := { Choice.ofTracks
        (fun m => (L₁.apply_one _).symm.trans ((h₀' 1 m).trans (K.apply_one m)))
        (fun m => (L₁.apply_one _).symm.trans ((h₁' 1 m).trans (K'.apply_one m)))
        fun e => (t' e).some with
      strips := A'
      strips_eq := hA' }
    whole := { Choice.ofTracks (fun m => ?_) (fun m => ?_) fun e => (s e).some with
      strips := B
      strips_eq := hB }
    map := f
    map_left := hf
    map_right := hf'
    map_whole := he
    differsBy_left := fun γ' γ g hw h => h.moved L₀.symm J.symm fun t => hJ _ _ _ hw
    differsBy_right := fun γ' γ g hw h => h.moved L₁.symm J.symm fun t => hJ' _ _ _ hw },
    rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact (he _ ⟨_, fun h => (Q.source.offMarks m).2 (D.thin_subset h)⟩ rfl).trans
      ((hf (P.source.offMarks m) _ (D.source_eq.1 m)).trans
        ((L₀.apply_one _).symm.trans ((h₀ 1 m).trans (H.apply_one m))))
  · exact (he _ ⟨_, fun h => (Q.target.offMarks m).2 (D.thin_subset h)⟩ rfl).trans
      ((hf' (P'.target.offMarks m) _ (D.target_eq.1 m)).trans
        ((L₁.apply_one _).symm.trans ((h₁' 1 m).trans (K'.apply_one m))))

namespace Choice

variable {D : P.Composite P' Q} {a : Frame L} {b : Frame M} {c : Frame N} (d : D.Choice a b c)

open scoped Classical in
/-- The paths of both parts to the base point. -/
def path (w : ↥D.thinᶜ) : Path (d.map w) x :=
  if h : ∃ v : ↥P.graph.supportᶜ, (w : Q.space.W) = D.j₀ v.1 then
    (d.left.path h.choose).cast (d.map_left _ _ h.choose_spec) rfl
  else
    have h' : ∃ v : ↥P'.graph.supportᶜ, (w : Q.space.W) = D.j₁ v.1 := by
      obtain ⟨v, hv⟩ | ⟨v, hv⟩ := D.range_union.symm ▸ mem_univ w.1
      · exact (h ⟨⟨v, fun hs => w.2 (.inl ⟨v, hs, hv⟩)⟩, hv.symm⟩).elim
      · exact ⟨⟨v, fun hs => w.2 (.inr ⟨v, hs, hv⟩)⟩, hv.symm⟩
    (d.right.path h'.choose).cast (d.map_right _ _ h'.choose_spec) rfl

theorem path_left (v : ↥P.graph.supportᶜ) (w : ↥D.thinᶜ) (h : (w : Q.space.W) = D.j₀ v.1) (t : I) :
    d.path w t = d.left.path v t := by
  have h' : ∃ v : ↥P.graph.supportᶜ, (w : Q.space.W) = D.j₀ v.1 := ⟨v, h⟩
  obtain rfl : h'.choose = v :=
    Subtype.ext (D.isClosedEmbedding₀.injective (h'.choose_spec.symm.trans h))
  rw [path, dif_pos h']
  rfl

theorem path_right (v : ↥P'.graph.supportᶜ) (w : ↥D.thinᶜ) (h : (w : Q.space.W) = D.j₁ v.1)
    (t : I) : d.path w t = d.right.path v t := by
  by_cases h' : ∃ v : ↥P.graph.supportᶜ, (w : Q.space.W) = D.j₀ v.1
  · obtain ⟨u, hu⟩ := h'
    obtain ⟨m, hm, hm'⟩ := D.isSplit.exists_eq _ _ (hu.symm.trans h)
    have hM : m ∈ M.marksᶜ := fun h => u.2 (hm ▸ (P.target.mem_marks m).2 h)
    rw [d.path_left u w hu, d.left.target.path_eq ⟨m, hM⟩ u hm.symm,
      d.right.source.path_eq ⟨m, hM⟩ v hm'.symm]
  · have h'' : ∃ v : ↥P'.graph.supportᶜ, (w : Q.space.W) = D.j₁ v.1 := ⟨v, h⟩
    obtain rfl : h''.choose = v :=
      Subtype.ext (D.isClosedEmbedding₁.injective (h''.choose_spec.symm.trans h))
    rw [path, dif_neg h']
    rfl

/-- The copy of a stratum of the composite. -/
def corner (s : Q.graph.Stratum) : ↥D.thinᶜ :=
  ⟨Q.graph.copy s, fun h => (Q.graph.copy s).2 (D.thin_subset h)⟩

/-- **The element at the copy of a stratum** by which the path of the composite and that of the
parts differ. -/
def turn (s : Q.graph.Stratum) : G :=
  T.fundamentalGroupEquiv (.op (FundamentalGroup.fromPath (.mk
    ((d.whole.path (Q.graph.copy s)).symm.trans
      ((d.path (corner s)).cast (d.map_whole _ _ rfl) rfl)))))

/-- The track of a stratum differs by the element at its copy from one that the path of the parts
runs back along. -/
theorem differsBy_turn (s : Q.graph.Stratum) {R : GGraph X x} {g : R.mapClass.Rep} {p : R.Point}
    {w : ↥R.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w} {η : Path (g.1.1 w) x}
    (hη : .mk η = (GGraph.image g γ).symm) (h : ∀ t, d.path (corner s) t = η t) :
    GGraph.DiffersBy T.fundamentalGroupEquiv d.whole.map g (d.whole.track s) γ (d.turn s) := by
  have e : g.1.1 w = d.whole.map.1.1 (Q.graph.copy s) := η.source.symm.trans ((h 0).symm.trans
    ((d.path (corner s)).source.trans (d.map_whole _ _ rfl).symm))
  refine ⟨e, congrArg (fun t => T.fundamentalGroupEquiv (.op (FundamentalGroup.fromPath t))) ?_⟩
  have h₁ : GGraph.image d.whole.map (d.whole.track s) =
      .mk (d.whole.path (Q.graph.copy s)).symm := by
    rw [Path.Homotopic.Quotient.mk_symm, d.whole.path_copy]
    induction GGraph.image d.whole.map (d.whole.track s) using Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg Path.Homotopic.Quotient.mk q.symm_symm.symm
  rw [h₁, ← hη]
  exact congrArg Path.Homotopic.Quotient.mk (congrArg (Path.trans _)
    (Path.ext (funext fun t => (h t).symm)))

theorem differsBy_arc_left (r : Fin P.graph.arcs) :
    GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₀.map
      (d.whole.track (.inl (D.part₀.arc r))) (d.left.track (.inl r))
        (d.turn (.inl (D.part₀.arc r))) :=
  have h := D.part₀.isPart.arc_eq_mid r (z := 1) (by norm_num)
  d.differsBy_left _ _ _ h (d.differsBy_turn _ (d.left.path_copy _) (d.path_left _ _ h))

theorem differsBy_coupon_left (r : Fin P.graph.coupons) :
    GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₀.map
      (d.whole.track (.inr (D.part₀.coupon r))) (d.left.track (.inr r))
        (d.turn (.inr (D.part₀.coupon r))) :=
  have h := D.part₀.isPart.2.1 r ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩
  d.differsBy_left _ _ _ h (d.differsBy_turn _ (d.left.path_copy _) (d.path_left _ _ h))

theorem differsBy_arc_right (r : Fin P'.graph.arcs) :
    GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₁.map
      (d.whole.track (.inl (D.part₁.arc r))) (d.right.track (.inl r))
        (d.turn (.inl (D.part₁.arc r))) :=
  have h := D.part₁.isPart.arc_eq_mid r (z := 1) (by norm_num)
  d.differsBy_right _ _ _ h (d.differsBy_turn _ (d.right.path_copy _) (d.path_right _ _ h))

theorem differsBy_coupon_right (r : Fin P'.graph.coupons) :
    GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₁.map
      (d.whole.track (.inr (D.part₁.coupon r))) (d.right.track (.inr r))
        (d.turn (.inr (D.part₁.coupon r))) :=
  have h := D.part₁.isPart.2.1 r ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩
  d.differsBy_right _ _ _ h (d.differsBy_turn _ (d.right.path_copy _) (d.path_right _ _ h))

/-- The track of an inserted coupon, followed to an arc, and that of a marked point differ by the
element at the copy of the coupon. -/
theorem differsBy_leg {R : ColouredXGraph S T.fundamentalGroupEquiv} {o : Bool} {f : M.EndIso R o}
    (hb : f.Fits b) {g : R.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x} (F : f.Choice b g η)
    {j : R.space.W → Q.space.W}
    (hj : ∀ (w : ↥R.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = j w →
      d.whole.map.1.1 w' = g.1.1 w)
    (hη : ∀ (w : ↥R.graph.supportᶜ) (w' : ↥D.thinᶜ), (w' : Q.space.W) = j w →
      ∀ t, d.path w' t = η w t) (m : M.marks) {c : Fin Q.graph.coupons} {top : Bool}
    {h : Fin Q.graph.arcs × Bool} (hc : Q.graph.legs c top = [h]) {A : R.graph.StripMap}
    {B : Q.graph.StripMap} (hA : ∀ p ∈ RibbonGraph.stripBox,
      RibbonGraph.block (h, false) ((B.map h p).1, 0, (B.map h p).2) =
        j (RibbonGraph.block (f.tip m, false) ((A.map (f.tip m) p).1, 0, (A.map (f.tip m) p).2)))
    (l) : GGraph.DiffersBy T.fundamentalGroupEquiv d.whole.map g
      (GGraph.leg (d.whole.track (.inr c)) top l) (F.track m) (d.turn (.inr c)) := by
  suffices key : ∀ {q : R.Point} {τ : R.Track q (.inl (f.tip m).1)},
      MarkedSurface.MapsTrack f.toFun (b.track m) τ →
        GGraph.DiffersBy T.fundamentalGroupEquiv d.whole.map g
          (GGraph.leg (d.whole.track (.inr c)) top l) τ (d.turn (.inr c)) from key (F.mapsTrack m)
  intro q τ hτ
  obtain rfl := f.eq_point hτ
  obtain rfl := f.mapsTrack_iff.1 hτ
  have hl : (Q.graph.legs c top).length = 1 := congrArg List.length hc
  have hl' : (Q.graph.legs c top).get l = h :=
    List.mem_singleton.1 (hc ▸ List.get_mem (Q.graph.legs c top) l)
  have ht : ¬ ∃ l : R.graph.Leg, l.tip = f.tip m := by
    rintro ⟨l, hl⟩
    exact (f.isTiled fun a q hq => (hb a).self_of_nhdsSet q hq).notMem_legs m l.1 l.2.1
      (hl ▸ List.get_mem _ _)
  obtain ⟨α, hα, hα₀, hα₁, hα'⟩ := B.exists_front h
  obtain ⟨β, hβ, hβ₀, hβ₁, hβ'⟩ := A.exists_front (f.tip m)
  have key : ∀ u : I, (Q.graph.legPath c top l (α u) : Q.space.W) =
      j (R.graph.copyPath (.inl (f.tip m).1) (RibbonGraph.endPlace (f.tip m).2)
        RibbonGraph.centre (β u)) := fun u => by
    have h := hA _ (RibbonGraph.front_mem u)
    rw [hα', hβ'] at h
    rw [RibbonGraph.legPath_eq_block hl l false, RibbonGraph.copyPath_eq_block ht false, hl']
    exact h
  have h₀ : (Q.graph.copy (.inr c) : Q.space.W) = j (f.offMarks (b.front m)) := by
    have h := key 0
    rw [hα₀, hβ₀, Path.source, Path.source] at h
    rw [h, hb.offMarks_front]
  have h₁ : GGraph.DiffersBy T.fundamentalGroupEquiv d.whole.map g (d.whole.track (.inr c))
      (p := f.point (b.point m)) ((b.way m).map f.offMarks) (d.turn (.inr c)) := by
    have aux : ∀ {y y' : X} (_ : y = y') (δ : Path x y) (δ' : Path x y') (ε : Path y x)
        (ε' : Path y' x) (_ : ∀ t, δ t = δ' t) (_ : ∀ t, ε t = ε' t),
        Path.Homotopic.Quotient.mk ε' = (Path.Homotopic.Quotient.mk δ').symm →
          Path.Homotopic.Quotient.mk ε = (Path.Homotopic.Quotient.mk δ).symm := by
      rintro y _ rfl δ δ' ε ε' hδ hε
      obtain rfl : δ = δ' := Path.ext (funext hδ)
      obtain rfl : ε = ε' := Path.ext (funext hε)
      exact id
    refine d.differsBy_turn _ (η := η (f.offMarks (b.front m))) ?_ (hη _ _ h₀)
    have h := b.path_front m
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (b.way m)
    rw [← hδ] at h ⊢
    exact aux (F.map_eq _ _ rfl) _ _ _ _ (fun t => F.map_eq _ _ rfl) (F.path_eq _ _ rfl) h
  rw [hb.track_eq]
  have h₂ := h₁.trans_mk ((Q.graph.legPath c top l).reparam α hα hα₀ hα₁)
    (((R.graph.copyPath (.inl (f.tip m).1) (RibbonGraph.endPlace (f.tip m).2)
      RibbonGraph.centre).cast (hb.offMarks_front m) rfl).reparam β hβ hβ₀ hβ₁)
    fun s => hj _ _ (key s)
  rw [Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reparam _ α hα hα₀ hα₁).symm⟩,
    Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reparam _ β hβ hβ₀ hβ₁).symm⟩] at h₂
  exact h₂

theorem differsBy_junction_left (hb : P.target.Fits b)
    (hA : ∀ h, ∀ p ∈ RibbonGraph.stripBox, RibbonGraph.block ((D.part₀.arc h.1, h.2), false)
      ((d.whole.strips.map (D.part₀.arc h.1, h.2) p).1, 0,
        (d.whole.strips.map (D.part₀.arc h.1, h.2) p).2) = D.j₀ (RibbonGraph.block (h, false)
          ((d.left.strips.map h p).1, 0, (d.left.strips.map h p).2))) (m : M.marks) (l) :
    GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₀.map
      (GGraph.leg (d.whole.track (.inr (D.junction m).coupon)) false l) (d.left.target.track m)
        (d.turn (.inr (D.junction m).coupon)) := by
  have hl : ((Q.graph.legs (D.junction m).coupon false).get l).1 =
      D.part₀.arc (P.target.tip m).1 := by simp [(D.junction m).legs_bottom]
  refine d.differsBy_left _ _ _ ?_ (d.differsBy_leg hb d.left.target (fun w w' h => ?_)
    d.path_left m (D.junction m).legs_bottom (hA _) l)
  · exact (congrArg (fun r => Q.graph.arc r (1 / 2, 1 / 2, 1)) hl).trans
      (D.part₀.isPart.arc_eq_mid _ (by norm_num))
  · exact (d.map_whole w' ⟨w', fun h => w'.2 (D.thin_subset h)⟩ rfl).trans (d.map_left w _ h)

theorem differsBy_junction_right (hb : P'.source.Fits b)
    (hA : ∀ h, ∀ p ∈ RibbonGraph.stripBox, RibbonGraph.block ((D.part₁.arc h.1, h.2), false)
      ((d.whole.strips.map (D.part₁.arc h.1, h.2) p).1, 0,
        (d.whole.strips.map (D.part₁.arc h.1, h.2) p).2) = D.j₁ (RibbonGraph.block (h, false)
          ((d.right.strips.map h p).1, 0, (d.right.strips.map h p).2))) (m : M.marks) (l) :
    GGraph.DiffersBy T.fundamentalGroupEquiv D.gluedMap D.part₁.map
      (GGraph.leg (d.whole.track (.inr (D.junction m).coupon)) true l) (d.right.source.track m)
        (d.turn (.inr (D.junction m).coupon)) := by
  have hl : ((Q.graph.legs (D.junction m).coupon true).get l).1 =
      D.part₁.arc (P'.source.tip m).1 := by simp [(D.junction m).legs_top]
  refine d.differsBy_right _ _ _ ?_ (d.differsBy_leg hb d.right.source (fun w w' h => ?_)
    d.path_right m (D.junction m).legs_top (hA _) l)
  · exact (congrArg (fun r => Q.graph.arc r (1 / 2, 1 / 2, 1)) hl).trans
      (D.part₁.isPart.arc_eq_mid _ (by norm_num))
  · exact (d.map_whole w' ⟨w', fun h => w'.2 (D.thin_subset h)⟩ rfl).trans (d.map_right w _ h)

end Choice

end Composite

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
