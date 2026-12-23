/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.CutExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Colours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Composite
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.GluedTracks

/-!
# Graphs with cut arcs of an upright graph that is glued from two

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.tied`: an upright graph each of whose arcs meets a coupon,
  as a graph with cut arcs, for given tracks.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.tracksAgree`: the tracks of an embedded graph go along.
* `FurtherTheorems.GraphHQFT.UprightBordism.Cutting.exists_colouringIso`: the colours of an embedded
  graph.
* `FurtherTheorems.GraphHQFT.UprightBordism.Gluing.exists_gluing`: if a coloured upright graph is glued
  from two along a coloured surface, then so is a graph with cut arcs that refines it.
-/

open Set CategoryTheory TensorCat
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

/-- An upright graph each of whose arcs meets a coupon, as a graph with cut arcs. -/
def UprightCobordism.tiedCutting (P : UprightCobordism M N) (h : P.graph.IsTied) : P.Cutting where
  space := P.space
  toDiffeomorph := .refl _ _ _
  isPreserving := HQFT.ManifoldOrientation.isPreserving_id _
  graph := P.graph.toCut
  refines := h.refinement
  thick_eq _ _ _ _ := rfl

theorem along_eq_cast {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K] {κ : C(K, X)}
    {s t : K} (h : s = t) {y z : X} (hy : κ s = y) (hz : κ t = z) : along κ hy hz =
      (Path.Homotopic.Quotient.refl y).cast rfl (hz.symm.trans ((congrArg κ h.symm).trans hy)) := by
  subst h hy hz
  exact along_self rfl rfl

namespace UprightBordism

/-- Tracks of the arcs that begin with the tracks of the marked points. -/
theorem exists_arcTrack {P : UprightBordism M N} (h : P.graph.IsTied) :
    ∃ ρ : ∀ b, Path.Homotopic.Quotient x (P.map (P.graph.front b 1)),
      ∀ i, ρ (P.arcAt i) = (markTrack i).trans (P.tileClass i) := by
  have H : ∀ i, P.arcAt i ∉ range (P.graph.leg !markEnd i) := fun i =>
    (P.graph.arc_level_mem_boundary_iff _ _ mid_mem_unitTile).1
      (P.tile_eq i _ mid_mem_unitTile ▸ P.range_place ▸ mem_range_self _)
  refine exists_pi_extend (fun b => ⟨P.colouring.track b⟩) (fun i j e => P.mark_eq e ?_) _
  obtain ⟨top, ht⟩ := h (P.arcAt i)
  have h₁ : top ≠ !markEnd i := fun e => H i (e ▸ ht)
  have h₂ : top ≠ !markEnd j := fun e' => H j (e' ▸ e ▸ ht)
  exact Bool.not_inj ((Bool.eq_not.2 h₁.symm).trans (Bool.eq_not.2 h₂.symm).symm)

section Tied

variable {P : UprightBordism M N} (h : P.graph.IsTied)
  (ρ : ∀ b, Path.Homotopic.Quotient x (P.map (P.graph.front b 1)))

/-- A path in the class of tracks of a strand that is given by a track of its arc. -/
def tiedTrack (r : P.graph.toCut.Strand) :
    Path x ((P.tiedCutting h).map (P.graph.toCut.strandBase r)) :=
  ((ρ (P.graph.strandArc r)).trans
    ((P.tiedCutting h).refines.arcClass (P.tiedCutting h).agree rfl).symm).out

theorem tiedTrack_trans {r b} (hr : P.graph.strandArc r = b) :
    Path.Homotopic.Quotient.trans (.mk (tiedTrack h ρ r))
      ((P.tiedCutting h).refines.arcClass (P.tiedCutting h).agree hr) = ρ b := by
  subst hr
  refine (congrArg (Path.Homotopic.Quotient.trans · _) (Quotient.out_eq _)).trans ?_
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans ?_
  exact (congrArg _ (Path.Homotopic.Quotient.symm_trans _)).trans
    (Path.Homotopic.Quotient.trans_refl _)

variable {ρ} in
/-- **An upright graph each of whose arcs meets a coupon, as a graph with cut arcs**, for given
tracks. -/
def tied (hρ : ∀ i, ρ (P.arcAt i) = (markTrack i).trans (P.tileClass i))
    (T : ∀ c, Path x ((P.tiedCutting h).map (P.graph.toCut.couponBase c))) : P.Cutting where
  toCutting := P.tiedCutting h
  track := tiedTrack h ρ
  couponTrack := T
  track_eq _ i hr _ _ := (tiedTrack_trans h ρ hr).trans (hρ i)
  colour _ := _
  iso _ := Iso.refl _

end Tied

section Embedding

variable {M' N' : LabelledSurface S φ} {P₀ : UprightBordism M' N'} {P : UprightBordism M N}
  {F : P₀.graph.Embedding P.graph} (hF : UprightGraph.Refinement.Agree F.map P.map P₀.map)
  (h₀ : P₀.graph.IsTied) (h : P.graph.IsTied)

theorem height_strand (r : P₀.graph.toCut.Strand) (t : I) :
    (P.tiedCutting h).refines.height (F.strands.toCut.strand r) t = t :=
  UprightGraph.Refinement.eq_height _ rfl

include hF h₀ h in
/-- The start of a strand in the strand of the larger graph. -/
theorem map_strand (r : P₀.graph.toCut.Strand) :
    ((P.graph.toCut.uprightMap (P.tiedCutting h).map).comp
        (P.graph.toCut.toUpright.front (F.strands.toCut.strand r)))
          (F.height (P₀.graph.strandArc r) 1) =
      P₀.graph.toCut.uprightMap (P₀.tiedCutting h₀).map (P₀.graph.toCut.toUpright.front r 1) := by
  have H := (P.tiedCutting h).refines.map_front_eq (P.tiedCutting h).agree
    (F.strands.strandArc_toCut r) (F.height (P₀.graph.strandArc r) 1)
  rw [height_strand] at H
  exact H.symm.trans (F.map_front_eq hF rfl 1)

/-- The classes of paths from the start of a strand to that of its arc. -/
theorem arcClass_trans_arcClass (r : P₀.graph.toCut.Strand) :
    (along (((P.graph.toCut.uprightMap (P.tiedCutting h).map)).comp
      (P.graph.toCut.toUpright.front (F.strands.toCut.strand r)))
        (s := F.height (P₀.graph.strandArc r) 1) (t := 1) (map_strand hF h₀ h r) rfl).trans
      (((P.tiedCutting h).refines.arcClass (P.tiedCutting h).agree
        (F.strands.strandArc_toCut r)).trans (F.arcClass hF rfl)) =
      (P₀.tiedCutting h₀).refines.arcClass (P₀.tiedCutting h₀).agree rfl := by
  have hr : P.graph.strandArc (F.strands.toCut.strand r) = F.arc (P₀.graph.strandArc r) :=
    F.strands.strandArc_toCut r
  have H := along_comp (κ := P.map.comp (P.graph.front (F.arc (P₀.graph.strandArc r))))
    (κ' := ((P.graph.toCut.uprightMap (P.tiedCutting h).map)).comp
      (P.graph.toCut.toUpright.front (F.strands.toCut.strand r)))
    ((P.tiedCutting h).refines.height _)
    (fun t => ((P.tiedCutting h).refines.map_front_eq (P.tiedCutting h).agree hr t).symm)
    (s := F.height (P₀.graph.strandArc r) 1) (t := 1) (map_strand hF h₀ h r) rfl
  refine (congrArg (Path.Homotopic.Quotient.trans · _) H).trans ?_
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
  refine (congrArg (Path.Homotopic.Quotient.trans · _) (along_trans _ _ _)).trans ?_
  refine (along_trans _ _ _).trans ((along_eq_cast (height_strand h r _) _ _).trans ?_)
  exact (along_eq_cast (UprightGraph.Refinement.eq_height _ rfl) _ _).symm

include hF in
theorem exists_couponTrack (T : ∀ c, Path x ((P.tiedCutting h).map (P.graph.toCut.couponBase c))) :
    ∃ T₀ : ∀ c, Path x ((P₀.tiedCutting h₀).map (P₀.graph.toCut.couponBase c)),
      ∀ c, ∃ e, T (F.strands.toCut.coupon c) = (T₀ c).cast rfl e :=
  have H := fun c => hF ⟨P.graph.toCut.couponBase (F.strands.toCut.coupon c), _⟩
    ⟨P₀.graph.toCut.couponBase c, _⟩ (F.strands.toCut.map_coupon c _
      (FurtherProofs.HQFTComparison.poleBox_mem false)).symm
  ⟨fun c => (T _).cast rfl (H c).symm, fun c => ⟨H c, rfl⟩⟩

section Tracks

variable {ρ₀ : ∀ b, Path.Homotopic.Quotient x (P₀.map (P₀.graph.front b 1))}
  {hρ₀ : ∀ i, ρ₀ (P₀.arcAt i) = (markTrack i).trans (P₀.tileClass i)}
  {T₀ : ∀ c, Path x ((P₀.tiedCutting h₀).map (P₀.graph.toCut.couponBase c))}
  {ρ : ∀ b, Path.Homotopic.Quotient x (P.map (P.graph.front b 1))}
  {hρ : ∀ i, ρ (P.arcAt i) = (markTrack i).trans (P.tileClass i)}
  {T : ∀ c, Path x ((P.tiedCutting h).map (P.graph.toCut.couponBase c))}
  (H : ∀ b, (ρ (F.arc b)).trans (F.arcClass hF rfl) = ρ₀ b)
  (hT : ∀ c, ∃ e, T (F.strands.toCut.coupon c) = (T₀ c).cast rfl e)
  {hs : ∀ v ∉ P₀.graph.toCut.support, F.map v ∉ P.graph.toCut.support}
  {hg : ∀ v, (P.tiedCutting h).map (F.strands.toCut.offMap hs v) = (P₀.tiedCutting h₀).map v}

include H hT

/-- **The tracks of the strands go along** if those of the arcs do. -/
theorem tracksAgree : F.strands.toCut.TracksAgree hs hg (tied h₀ hρ₀ T₀).bordism.colouring
    (tied h hρ T).bordism.colouring := by
  refine CutGraph.Embedding.tracksAgree (fun c => ?_) fun r => ⟨F.height (P₀.graph.strandArc r) 1,
    map_strand hF h₀ h r, ?_, trans_right_cancel (γ := ((P.tiedCutting h).refines.arcClass
      (P.tiedCutting h).agree (F.strands.strandArc_toCut r)).trans (F.arcClass hF rfl)) ?_⟩
  · obtain ⟨e, h⟩ := hT c
    exact ⟨e, congrArg Path.Homotopic.Quotient.mk h⟩
  · exact (F.front_eq (P₀.graph.strandArc r) 1).trans (congrArg
      (fun b => P.graph.arc b (1 / 2, F.height (P₀.graph.strandArc r) 1, 1))
        (F.strands.strandArc_toCut r).symm)
  · have h₁ := tiedTrack_trans h ρ (F.strands.strandArc_toCut r)
    have h₂ := (congrArg _ (arcClass_trans_arcClass hF h₀ h r)).trans (tiedTrack_trans h₀ ρ₀ rfl)
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans ?_
    refine (congrArg (Path.Homotopic.Quotient.trans · _) h₁).trans ((H _).trans ?_)
    exact h₂.symm.trans (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

end Tracks

/-- **The colours of an embedded graph with cut arcs** are those of the larger one. -/
theorem Cutting.exists_colouringIso (E : F.ColouringIso hF P.colouring P₀.colouring)
    (D₀ : P₀.Cutting) (D : P.Cutting) {F' : D₀.graph.Embedding D.graph}
    (hR : F'.Refines F D₀.refines D.refines) {hs hg}
    (hu : F'.TracksAgree hs hg D₀.bordism.colouring D.bordism.colouring) :
    ∃ E' : F'.toPart.ColouringIso D₀.bordism.colouring D.bordism.colouring, ∀ r, ∃ e,
      S.action.compIso e (E'.iso r ≪≫ D.refines.arcIso D.agree D.iso (hR.arc_strand r))
        (E.iso (D₀.refines.arc r)) = D₀.iso r :=
  ⟨hu.colouringIsoOfRefines hR hF D₀.agree D.agree E D₀.refinement.colouringIso
    D.refinement.colouringIso, fun r => ⟨_, hu.compIso_strandIso hR hF D₀.agree D.agree E
      D₀.refinement.colouringIso D.refinement.colouringIso r⟩⟩

/-- The colour at a marked point. -/
theorem Cutting.isoAt_eq {P : UprightBordism M N} (D : P.Cutting) (r) {h i}
    (hr : D.bordism.mark (⟨r.1.1, h⟩, r.1.2) = i) : ∃ (hr' : D.refines.arc r = P.arcAt i) (hb : _),
      D.bordism.isoAt r hr = D.refines.arcIso D.agree D.iso hr' ≪≫
        (S.action.congrIso hb).app _ ≪≫ (P.colourIso i).symm := by
  subst hr
  exact ⟨_, _, Iso.ext (Category.comp_id _)⟩

/-- The colours of a strand and of the marked point at its end, in both graphs. -/
theorem arcIso_trans {F : P₀.graph.Embedding P.graph}
    {hF : UprightGraph.Refinement.Agree F.map P.map P₀.map}
    (E : F.ColouringIso hF P.colouring P₀.colouring) (D₀ : P₀.Cutting) (D : P.Cutting) {r s}
    (hs₀ : D.refines.arc s = F.arc (D₀.refines.arc r)) (ι : D₀.colour r ≅ D.colour s) {e}
    (hι : S.action.compIso e (ι ≪≫ D.refines.arcIso D.agree D.iso hs₀) (E.iso _) = D₀.iso r)
    {a₀ b'} (h₀ : D₀.refines.arc r = a₀) (hb' : F.arc a₀ = b') (hs : D.refines.arc s = b') {Z : B}
    {c' b : G}
    (hc : D₀.refines.arcElem D₀.agree φ h₀ (.mk (D₀.track r)) (P₀.colouring.track a₀) = c')
    (hb : D.refines.arcElem D.agree φ hs (.mk (D.track s)) (P.colouring.track b') = b) :
    ∃ h, ∀ f : Z ≅ (S.action.F b).obj (P.colouring.colour b'),
      D₀.refines.arcIso D₀.agree D₀.iso h₀ ≪≫ (S.action.congrIso hc).app _ ≪≫
          (S.action.compIso h f (F.arcIso hF E.iso hb')).symm =
        ι ≪≫ D.refines.arcIso D.agree D.iso hs ≪≫ (S.action.congrIso hb).app _ ≪≫ f.symm := by
  subst h₀ hb' hb hc
  refine ⟨e, fun f => ?_⟩
  have H := S.action.compIso_trans_symm e (ι ≪≫ D.refines.arcIso D.agree D.iso hs₀) f (E.iso _)
  rw [hι] at H
  have key : ∀ {X Y Y' : B} {a a' : G} {α : X ≅ (S.action.F a).obj Y}
      {α' : X ≅ (S.action.F a').obj Y'} {γ : Z ≅ (S.action.F a).obj Y}
      {γ' : Z ≅ (S.action.F a').obj Y'}, α ≪≫ γ.symm = α' ≪≫ γ'.symm →
        α ≪≫ (S.action.congrIso rfl).app _ ≪≫ γ.symm =
          α' ≪≫ (S.action.congrIso rfl).app _ ≪≫ γ'.symm := fun H => by
    ext
    simpa [GroupAction.congrIso] using congrArg Iso.hom H
  exact (key H).trans (Iso.trans_assoc _ _ _)

end Embedding

theorem Cutting.arcElem_congr {P : UprightBordism M N} (D : P.Cutting) {s s'} (e : s = s') {b'}
    (hs : D.refines.arc s = b') (hs' : D.refines.arc s' = b') :
    D.refines.arcElem D.agree φ hs (.mk (D.track s)) (P.colouring.track b') =
      D.refines.arcElem D.agree φ hs' (.mk (D.track s')) (P.colouring.track b') := by
  subst e
  rfl

/-- The colour of a strand does not depend on its name. -/
theorem Cutting.symm_trans_eq {P : UprightBordism M N} (D : P.Cutting) {s s'} (e : s = s') {b'}
    (hs : D.refines.arc s = b') (hs' : D.refines.arc s' = b') {b} (hb) (hb') {Z Z₀ Z₁ : B}
    (f : Z ≅ (S.action.F b).obj (P.colouring.colour b')) (ι₀ : Z₀ ≅ D.colour s)
    (ι₁ : Z₁ ≅ D.colour s') : (ι₀ ≪≫ D.refines.arcIso D.agree D.iso hs ≪≫
        (S.action.congrIso hb).app _ ≪≫ f.symm).symm ≪≫ ι₀ ≪≫ eqToIso (congrArg D.colour e) =
      (ι₁ ≪≫ D.refines.arcIso D.agree D.iso hs' ≪≫
        (S.action.congrIso hb').app _ ≪≫ f.symm).symm ≪≫ ι₁ := by
  subst e
  ext
  simp

/-- **If a coloured upright graph is glued from two, then so is a graph with cut arcs that refines
it**, for graphs each of whose arcs meets a coupon. -/
theorem Gluing.exists_gluing {P₀ : UprightBordism M N} {P₁ : UprightBordism N L}
    {P : UprightBordism M L} (g : P₀.Gluing P₁ P) (h₀ : P₀.graph.IsTied) (h₁ : P₁.graph.IsTied)
    (h : P.graph.IsTied) : ∃ (D₀ : P₀.Cutting) (D₁ : P₁.Cutting) (D : P.Cutting),
      Nonempty (CutBordism.Gluing D₀.bordism D₁.bordism D.bordism) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_arcTrack h₀
  obtain ⟨ρ₁, hρ₁⟩ := exists_arcTrack h₁
  obtain ⟨ρ, hl, hr, hρ⟩ := g.exists_tracks h₀ h₁ h hρ₀ hρ₁
  have key : ∀ D : P.toUprightCobordism.Cutting,
      Nonempty (∀ c, Path x (D.map (D.graph.couponBase c))) := fun D => by
    obtain ⟨D', rfl⟩ := P.exists_toCutting_eq D
    exact ⟨D'.couponTrack⟩
  obtain ⟨T⟩ := key (P.tiedCutting h)
  obtain ⟨T₀, hT₀⟩ := exists_couponTrack g.map_left h₀ h T
  obtain ⟨T₁, hT₁⟩ := exists_couponTrack g.map_right h₁ h T
  have hg := ((g.isGlued.strands h₀).symm.strands h₁).symm.toCut
  have hu₀ := tracksAgree (hρ₀ := hρ₀) (hρ := hρ) g.map_left h₀ h hl hT₀
    (hs := fun _ => mt hg.map_mem_support_iff.1) (hg := fun v => g.map_left _ _ rfl)
  have hu₁ := tracksAgree (hρ₀ := hρ₁) (hρ := hρ) g.map_right h₁ h hr hT₁
    (hs := fun _ => mt hg.symm.map_mem_support_iff.1) (hg := fun v => g.map_right _ _ rfl)
  obtain ⟨E₀, hE₀⟩ := Cutting.exists_colouringIso g.map_left g.isoLeft (tied h₀ hρ₀ T₀)
    (tied h hρ T) (g.left.refines_toCut h₀ h) hu₀
  obtain ⟨E₁, hE₁⟩ := Cutting.exists_colouringIso g.map_right g.isoRight (tied h₁ hρ₁ T₁)
    (tied h hρ T) (g.right.refines_toCut h₁ h) hu₁
  exact ⟨tied h₀ hρ₀ T₀, tied h₁ hρ₁ T₁, tied h hρ T, ⟨{
    left := g.left.strands.toCut
    right := g.right.strands.toCut
    isGlued := hg
    map_left := fun v w e => g.map_left _ _ e
    map_right := fun v w e => g.map_right _ _ e
    isoLeft := E₀
    isoRight := E₁
    left_inl := g.left_inl
    right_inr := g.right_inr
    left_inr := g.left_inr
    tracksLeft := hu₀
    tracksRight := hu₁
    colour_inl := fun r _ _ a hr hs => by
      obtain ⟨hr', hb, e₁⟩ := (tied h₀ hρ₀ T₀).isoAt_eq r hr
      obtain ⟨hs', hb', e₂⟩ := (tied h hρ T).isoAt_eq _ hs
      obtain ⟨e, he⟩ := hE₀ r
      obtain ⟨e', H⟩ := arcIso_trans g.isoLeft (tied h₀ hρ₀ T₀) (tied h hρ T) _ (E₀.iso r) he hr'
        (g.left_arcAt a).1 hs' hb hb'
      rw [e₁, e₂, ← g.colour_inl a (g.left_arcAt a).1 e']
      exact (H _).symm
    colour_inr := fun r _ _ a hr hs => by
      obtain ⟨hr', hb, e₁⟩ := (tied h₁ hρ₁ T₁).isoAt_eq r hr
      obtain ⟨hs', hb', e₂⟩ := (tied h hρ T).isoAt_eq _ hs
      obtain ⟨e, he⟩ := hE₁ r
      obtain ⟨e', H⟩ := arcIso_trans g.isoRight (tied h₁ hρ₁ T₁) (tied h hρ T) _ (E₁.iso r) he hr'
        (g.right_arcAt a).1 hs' hb hb'
      rw [e₁, e₂, ← g.colour_inr a (g.right_arcAt a).1 e']
      exact (H _).symm
    colour_seam := fun r r' _ _ a hr hr' e => by
      obtain ⟨hr₀, hb₀, e₀⟩ := (tied h₀ hρ₀ T₀).isoAt_eq r hr
      obtain ⟨hr₁, hb₁, e₁⟩ := (tied h₁ hρ₁ T₁).isoAt_eq r' hr'
      obtain ⟨_, he₀⟩ := hE₀ r
      obtain ⟨_, he₁⟩ := hE₁ r'
      have ha := (g.left_arcAt_inr a).1.symm
      have hs := (g.left.strands.strandArc_toCut r).trans (congrArg g.left.arc hr₀)
      have hs' := (g.right.strands.strandArc_toCut r').trans ((congrArg g.right.arc hr₁).trans ha)
      obtain ⟨k₀, H₀⟩ := arcIso_trans g.isoLeft (tied h₀ hρ₀ T₀) (tied h hρ T) _ (E₀.iso r) he₀ hr₀
        rfl hs hb₀ rfl
      obtain ⟨k₁, H₁⟩ := arcIso_trans g.isoRight (tied h₁ hρ₁ T₁) (tied h hρ T) _ (E₁.iso r') he₁
        hr₁ ha hs' hb₁ ((tied h hρ T).arcElem_congr e hs hs').symm
      obtain ⟨f, hf₀, hf₁⟩ := g.colour_seam a ha _ k₀ k₁
      rw [e₀, e₁, ← hf₀, ← hf₁]
      exact (congrArg (·.symm ≪≫ _) (H₀ f)).trans
        (((tied h hρ T).symm_trans_eq e hs hs' _ _ f _ _).trans
          (congrArg (·.symm ≪≫ _) (H₁ f)).symm) }⟩⟩

end UprightBordism

end FurtherTheorems.GraphHQFT

end
